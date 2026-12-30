# 2D — réserver puis annuler immédiatement

## SEQ-1 : preuve dans le modèle complet

Sur un [état 2C valide](../examples-invariant/README.md), pour un identifiant
absent et une demande I32 strictement positive qui tient dans le disponible,
`Pendula.StockSequence.seq_1` établit deux succès obligatoires. L'annulation
vise le même identifiant et reçoit exactement l'état rendu par la réservation.
Le disponible et le total retrouvent leurs valeurs initiales, la cible est de
nouveau absente et l'observation de **tout autre identifiant** est identique
(absence ou présence avec quantité et titulaire). L'ordre de la liste n'est
pas une observation.

La preuve réutilise les deux branches de succès et compose leurs cadres.
La validité de l'état intermédiaire est déduite de celle de l'état initial :
disponible et quantités non négatifs, somme exacte **au plus** égale au total
I32. Une marge et des réservations présentes à quantité zéro restent possibles.
Ce n'est pas une nouvelle règle d'appel : les six issues du contrat 2B, leur
priorité, `Transitions.pdl` et le moteur ne changent pas.

| Témoin Lean | Résultat vérifié |
|---|---|
| `s2_observations` | Total 12, disponible 10, B présente pour 2 (titulaire 82). Réserver 3 pour A (titulaire 71) laisse 7, puis annuler A rend 10. B reste intacte, A est absente à la fin, ainsi qu'un troisième identifiant. |
| `s2_missing_restitution` | A disparaît, le cadre seul est respecté et l'état reste valide, mais le disponible reste à 7 et la somme a diminué : SEQ-1 échoue. |
| `s2_changed_holder` | Disponible restauré à 10 et somme conservée, mais le titulaire de B passe de 82 à 71 : le cadre et SEQ-1 échouent. |
| `s2_initial_refusal` | Pour la demande admissible de S2, `StockInsuffisant` ne peut pas satisfaire SEQ-1 : le premier succès est exigé, pas simplement décrit s'il arrive. |

## Appels K/2 exécutés, séparément

`TestSequence.lean` lit le vrai `Transitions.pdl`, le compile et exécute
`UnitK.run`. Pour chaque observation (la cible, B présente ou un identifiant
absent), le test projette **le même état avant**. Il compare le premier succès
à la projection du modèle après réservation, puis passe à l'annulation la
valeur réellement rendue par le premier appel. Le second succès est comparé
à la projection initiale entière. Outre S2, le test réserve tout le disponible
à la borne I32 maximale et le restaure ; B, présente avec une quantité et un
code titulaire à zéro, ne doit pas être confondue avec une absence.

Les codes choisis distinguent les identifiants comparés et restent les mêmes
dans les deux appels. Les essais utilisent le décodage et le budget de
production (100 000 étapes par appel) pour ces entrées seulement. Il n'y a ni
preuve universelle de la liaison au moteur ni verdict strict K/2 ; le test ne
stocke aucune collection et ne couvre ni interférence ni concurrence.

### Contre-épreuves internes J2

Sur S2, le corpus vérifie aussi le refus `res_stock` de la demande 11 depuis
l'état initial : l'issue `StockInsuffisant` ne contient aucun état de
remplacement. Pour les trois contre-épreuves, il observe B et conserve
l'oracle nominal issu du modèle. Chaque variante est construite en mémoire à
partir du vrai `Transitions.pdl`, sans modifier le fichier. Le corps muté est
compilé avec le contrat intact puis avec une clause de fixture alignée ; le
même appel K/2 est exécuté avec les deux contrats au point de divergence.

| Séquence | Clause | Étape | Premier écart (attendu → observé) |
|---|---|---|---|
| `S2-refus-systematique` | `res_succes` | 1, réserver | `issue` : `success` → `StockInsuffisant` ; pas d'annulation |
| `S2-restitution-a-7` | `ann_succes` | 2, annuler | `disponible` : `10` → `7` |
| `S2-titulaire-B-altere` | `ann_succes` | 2, annuler | `observation.titulaire` de B : `82` → `71` |

Chaque cas exige deux lignes JSON du **corpus**, pas un format CLI de
production : `S2_CONTRACT_REJECTED` (`tag=POSTCONDITION`, sans valeur
observée) puis `S2_FIRST_DIFFERENCE` avec la clause, la séquence, l'étape,
l'hôte et le champ accompagné des valeurs attendue et observée. La
comparaison porte sur les valeurs typées : l'issue d'abord, puis les champs
dans l'ordre de la projection (`disponible`, `total`, `cible`,
`observation`), en descendant dans les enregistrements. Une faute du moteur,
un écart inattendu ou une variante indiscernable fait échouer le test.
Ces observations ne constituent ni un certificat SEQ-1 de bout en bout
ni une réception J2.

## Contrôle local

Depuis la racine d'une copie propre, avec la chaîne Lean 4.37.1 déjà installée
([guide](../README.md)), utiliser PowerShell ou adapter les séparateurs de
chemins sous Ubuntu. Aucun exécutable applicatif à construire.

```powershell
lake --no-cache build +Pendula.Eval
lake --no-cache env lean -R examples-invariant '-DElab.async=false' '-DwarningAsError=true' -o .lake\build\lib\lean\ProofStock.olean examples-invariant\ProofStock.lean
lake --no-cache env lean -R examples-sequence '-DElab.async=false' '-DwarningAsError=true' -o .lake\build\lib\lean\ProofSequence.olean examples-sequence\ProofSequence.lean
lake --no-cache env lean '-DElab.async=false' '-DwarningAsError=true' -o .lake\build\lib\lean\ProofProjection.olean examples-invariant\ProofProjection.lean
lake --no-cache env lean '-DwarningAsError=true' --run TestTransitions.lean
lake --no-cache env lean '-DElab.async=false' '-DwarningAsError=true' examples-sequence\TestSequence.lean
```

Exiger un retour nul à chaque étape, les cinq déclarations 2D sans dépendance
axiomatique, `2C K2_DIFFERENTIAL 216 appels` et `2D SEQ-1 K2_COMPOSED 6 séquences`
(12 appels), avec le préfixe de l'hôte, ainsi que les deux diagnostics attendus
par variante sur chacun des deux hôtes. Les résultats d'exécution ne sont pas
des preuves.

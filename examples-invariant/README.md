# 2C — invariant et cadre d'une transition

Ce premier démonstrateur Lean modélise **un état complet et un seul appel**.
Il n'étend ni la [projection 2B](../examples-transitions/README.md), ni le
langage Pendula, ni le format des certificats K/2.
Le [lot 2D](../examples-sequence/README.md) réutilise ce modèle pour composer
une réservation et son annulation immédiate.

## Hypothèses et résultats

L'état mathématique contient le disponible, le total et une liste finie des
réservations présentes. Les clés y sont uniques pour qu'une observation
désigne une seule réservation et que chaque réservation soit comptée une seule
fois. Un identifiant quelconque peut être absent ; il n'y a pas de capacité
fixe. L'ordre des entrées n'est pas une observation métier. Seule l'égalité
des identifiants est nécessaire ; les titulaires sont des données explicites.

Le disponible, le total et les quantités présentes sont représentés par des
naturels dans le modèle, car ils sont non négatifs dans tout état valide.
`State.Valid` exige que le total soit dans la plage I32 et que `State.used`,
la somme exacte du disponible et de toutes les quantités présentes, soit
**au plus** le total. Ainsi le disponible et chaque quantité présente
sont eux-mêmes dans la plage I32 (`availableBound`, `reservationBound`).
Une demande signée reste de type Lean `Int32` et n'est convertie en naturel
qu'après le contrôle de positivité. Une réservation présente de quantité
zéro est autorisée par la règle d'état, même si `reserve` ne la crée pas.

| Clause du modèle | Énoncé vérifié |
|---|---|
| `res_preserves`, `ann_preserves` | Sous `State.Valid` avant l'appel, l'état effectif après l'appel reste valide et conserve exactement `State.used`. Le total et l'observation de **tout** autre identifiant sont préservés, que celui-ci soit absent ou présent avec sa quantité et son titulaire. |
| `res_succes`, `ann_succes` | La réservation crée la cible avec la quantité exacte et le titulaire reçu, en déduisant exactement cette quantité du disponible. L'annulation efface la cible, restitue la quantité lue avant l'appel et laisse le disponible au plus égal au total. |
| `holder_mutation`, `missing_restitution` | Changer seulement le titulaire non visé conserve la validité et la somme mais viole le cadre. Omettre une restitution peut conserver la validité et le cadre tout en changeant la somme. |

Un refus est une erreur sans état de remplacement : `after` rend exactement
l'état d'entrée. Les exemples contrôlent les six issues, les priorités
quantité → identifiant → stock, l'égalité demande/disponible, la présence à
quantité zéro et la restitution à la borne haute I32. Le cas au-delà de
cette borne est un état invalide, pas un refus métier. `State.Valid` est une
hypothèse des théorèmes, pas un nouveau contrôle d'entrée du moteur.

## Contrôle local

Depuis la racine, avec le Lean 4.37.1 isolé déjà installé (voir le
[guide](../README.md)) :

| Hôte | Commande |
|---|---|
| Windows x64 | `lean -DElab.async=false -DwarningAsError=true --run examples-invariant\ProofStock.lean` |
| Ubuntu x64 sous WSL 2 | `lean -DElab.async=false -DwarningAsError=true --run examples-invariant/ProofStock.lean` |

Exiger un retour nul, les huit déclarations annoncées sans dépendance
axiomatique, et la ligne `2C MODEL_ONLY` préfixée par l'hôte. Aucun objet du
projet, paquet ou exécutable applicatif n'est requis.

## Correspondance avec la projection 2B

[ProofProjection.lean](ProofProjection.lean) construit les valeurs
`Front.Value` du même état avant et de la même paire cible/observateur.
Changer l'observateur ne change ni l'état abstrait, ni la cible, ni les
arguments métier. Les deux codes d'identifiants comparés doivent être
distincts si les identifiants le sont (`View.noCollision`) ; aucune
injection globale n'est requise. Les codes I32 des titulaires sont
recopiés, avec le même encodage avant/après et pour le titulaire donné à la
réservation. Le modèle ne déduit pas l'identité d'un titulaire de son code.
L'absence est encodée par `false, 0, 0` ; une quantité zéro avec
`presente: true` n'est pas une absence.

| Théorèmes (`Pendula.StockProjection`) | Conclusion |
|---|---|
| `projection_fits` | Le disponible, le total et la quantité de toute réservation présente d'un état valide passent le vrai contrôle `Front.fitsI32`. |
| `res_quantite`, `res_identifiant`, `res_stock`, `ann_absente` | Pour les gardes indiquées par les clauses 2B, l'issue abstraite se projette exactement sur le motif attendu, sans état de remplacement ; `after` conserve l'état complet. |
| `res_succes`, `ann_succes` | Dans les branches de succès, la projection de l'état abstrait après l'appel a tous les champs attendus : disponible exact (soustraction ou restitution), total inchangé, cible créée ou effacée, observation égale à la nouvelle cible ou laissée inchangée. Le résultat du calcul passe `Front.fitsI32`, déduit de `State.Valid`, sans borne supplémentaire sur l'appel. |

### Contrôle local de la projection et du fichier 2B

Construire les modules Lean, sans cible exécutable. Depuis la racine :

```powershell
lake --no-cache build +Pendula.Eval
lake --no-cache env lean -R examples-invariant '-DElab.async=false' '-DwarningAsError=true' -o .lake\build\lib\lean\ProofStock.olean examples-invariant\ProofStock.lean
lake --no-cache env lean '-DElab.async=false' '-DwarningAsError=true' examples-invariant\ProofProjection.lean
```

Sous Ubuntu, remplacer les séparateurs de chemins par `/`. Exiger un retour
nul, les sept théorèmes sans axiome et `2C K2_DIFFERENTIAL 216 appels`. Le
`#eval` lit les octets UTF-8 de `Transitions.pdl`, appelle `parseSource` puis
`Front.build`, et passe **cette unité** à `UnitK.run`. Les entrées textuelles
du moteur sont produites depuis la projection et les arguments codés ; les
sorties sont comparées aux valeurs `Front.Value` du résultat abstrait, pas
au texte traduit. Le corpus comprend les six issues, les priorités, la
cible comme observateur ou un autre identifiant présent ou absent, un
disponible nul, un état avec marge, une réservation présente à quantité
zéro et la restitution au maximum. `UnitK.run` utilise le lecteur
d'arguments, le corps et les clauses de la commande CLI `run`, avec le
budget de production de 100 000 étapes.

### Frontière de la preuve

Les sept théorèmes portent sur les projections et le contrôle arithmétique,
**pas sur une égalité universelle avec `UnitK.run`**. Aucun AST Lean
recopié n'est utilisé comme preuve du fichier. Le corpus relie effectivement
les octets lus à l'AST exécuté, mais il ne prouve ni la fidélité de la lecture
et de la compilation, ni le décodage des arguments projetés sur tout le
domaine, ni le succès de l'évaluation et des clauses dans le budget pour
tous les appels. Pour une correspondance universelle, il reste à relier la
sémantique du code K lu aux six équations de projection, puis au résultat
de l'évaluateur réel, y compris ses contrôles et son budget.

Dans `Pendula/Eval.lean`, `UnitK.run` appelle `invoke`, qui est en
`private partial def` comme `evaluate` et `checkClauses` : leurs corps
exécutables ne sont pas des équations de réduction du noyau. Pour isoler
l'obstacle sans le lecteur, passer cette sonde à `lake --no-cache env lean
--stdin` après la construction. Le `#eval` donne `true`, mais le processus
rend 1 avec un échec attendu de `rfl` sur l'appel concret :

```lean
import Pendula.Eval
open Pendula.Front

def probe : UnitK :=
  let t : Token := .mk "" 1 1 "probe"
  let ty := Ty.outcome .i32 ["Absent"]
  let d : Decl Ty := .mk t false [] ty [] (.node t ty (.failure "Absent") [])
  .mk [d] [] []

#eval match probe.run "probe" [] with
  | .ok (.failure "Absent") => true
  | _ => false

example : probe.run "probe" [] = .ok (.failure "Absent") := rfl
```

Cette frontière ne réfute pas les transitions. Elle exige une décision
séparée pour rendre la sémantique exécutée accessible à la preuve. Aucun
verdict strict K/2, certificat, changement de portée ou résultat sur un
binaire n'est revendiqué.

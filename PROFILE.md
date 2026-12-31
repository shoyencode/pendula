# 1A — Référence de travail K/1 : maximum signé

## Intention et observations

Pour **toute** paire d'entiers signés sur 32 bits, retourner le plus grand.
Pas de précondition autre que le type, pas de refus métier, aucun effet.
Chaque entrée est un entier mathématique entre −2 147 483 648 et 2 147 483 647
inclus. Le premier argument est `a`, le second `b`. Pas de conversion en non signé.

| Identité | Sens |
|---|---|
| `max-i32`, K/1 | Si `b` est inférieur ou égal à `a`, prendre `a` ; sinon prendre `b`. |
| MAX-1 | La valeur rendue majore chacune des deux entrées. |
| MAX-2 | La valeur rendue est égale à l'une des entrées. |
| `Pendula.expected` | Le type d'entrée est habité et le programme K fixé satisfait les deux clauses sur tout le domaine. |

Le témoin d'habitabilité est zéro. `eval` est une fonction totale de Lean pour
ce seul fragment : un choix conditionnel et deux projections de valeurs. Il
n'y a ni boucle, ni appel externe, ni type d'issue sans retour. Cette totalité
ne dit rien sur la pile ou l'arrêt d'une machine physique.

| Entrées | Attendu | Anomalie à exclure |
|---|---|---|
| 2, 3 | 3 | 99 satisfait MAX-1 mais pas MAX-2 ; 2 viole MAX-1. |
| −1, 2 | 2 | Comparaison non signée. |
| −3, −3 | −3 | Oubli du cas d'égalité. |
| 2 147 483 647, −2 147 483 648 | 2 147 483 647 | Comparaison par soustraction machine susceptible de déborder. |

## Certificat inerte

`certificates\maximum.pcert` est un terme de preuve compact, écrit à la main.
Cinq lignes UTF-8 sans BOM, de tokens ASCII séparés par une espace. LF ou CRLF,
un seul saut terminal facultatif, au plus 1 024 octets. Pas d'import, de
commentaire, de chemin vers un module, d'extension ou de tactique dans ce format.

1. Sujet K/1, opération, comparaison et opérandes des deux branches.
2. Version du contrat et liste fixe des clauses, dans l'ordre MAX-1, MAX-2.
3. Règle `split-ge` : deux dérivations, sur la garde et sa négation.
4. Branche `then` : `refl-a` justifie la première borne, `guard` la seconde,
   `first` l'appartenance du résultat à la paire.
5. Branche `else` : `reverse` tire l'ordre inverse de la négation de la garde,
   `refl-b` justifie la seconde borne et `second` l'appartenance.

`Replay.lean` reconstruit une expression Lean par application de règles
fermées. Il ne se contente pas de comparer les tokens à un corrigé. Il soumet
le terme à `Environment.addDeclCore` avec contrôle activé, **contre le type
attendu du contrôleur**, indépendant du sujet fourni. Le noyau vérifie les
applications dans chacune des branches. Le contrôleur refuse ensuite toute
dépendance axiomatique rapportée par `Lean.collectAxioms`, y compris `sorryAx`
et `propext`. Les propriétés d'ordre utiles sont dérivées sans ces axiomes.

## Lecture des résultats

| Diagnostic | Interprétation |
|---|---|
| `CHECKED` avec le contexte et le statut décrits dans le guide | Terme accepté pour cette référence K locale seulement. |
| `K_SUBJECT`, `K_OPERAND`, `CONTRACT_MISMATCH` | Sujet ou promesse hors profil ; aucune renégociation automatique. |
| `KERNEL_BRANCH`, `KERNEL_SUBJECT`, `KERNEL_REJECTED` | Le noyau n'accepte pas le terme proposé pour la dérivation ou la racine attendue. Ce n'est pas une réfutation de la propriété. |
| `AXIOMS_FORBIDDEN`, `PROOF_RULE` | Dépendance axiomatique ou règle de preuve non autorisée. |
| `CERT_*`, `PROOF_ROOT`, `PROOF_ARITY`, `PROOF_BRANCH` | Paquet mal formé, surdimensionné ou incomplet. |
| `INDETERMINATE_*`, `TOOLCHAIN_MISMATCH` ou erreur du processus | Pas de preuve exploitable : terme manquant, objectif ouvert, version, accès ou ressources. |

`?` est un trou et `solver/1 success` sans dérivation est un témoin négatif.
Le contrôleur n'accepte pas une déclaration d'axiome, une réponse favorable
du solveur ou une liste de tests comme substitut d'une preuve.

## Ce qui reste de confiance

Le lecteur de données, la relation `post`, la définition de `eval`, la racine
`expected`, le contrôle d'axiomes, le noyau de Lean, la bibliothèque importée
de la distribution, son amorçage et le système hôte restent supposés corrects.
Une liste d'axiomes vide ne signifie pas que cet ensemble est prouvé.
Le contrôleur est indépendant du producteur, pas une deuxième implémentation
du noyau. Il ne vérifie pas le code d'un agent : le seul apport accepté du
producteur est le fichier de données.

Le profil est une **proposition**. Modifier le contrôleur changerait la racine
de confiance. La référence d'un contrôle officiel devra être authentifiée et
conservée en dehors de l'espace accessible à l'auteur. Aucune signature
d'approbation n'est simulée ici. Aucune propriété de texte Pendula, de
compilation, d'image PE/ELF ou d'exécution native n'est revendiquée.

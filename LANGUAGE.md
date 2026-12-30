# Pendula — du fichier `.pdl` à K/2

`compile` reçoit un ou plusieurs fichiers et écrit la vue canonique de l'unité
typée sur la sortie standard. `run` reçoit d'abord l'identité `Module::fonction`,
puis les fichiers, puis `--` et une valeur par paramètre. Il évalue l'arbre K,
et non le texte source. Chaque commande repart des sources. Aucun cache de
verdict, aucune relation de preuve entre K/1 et K/2. Pour reconstruire un jeu
de sources figé plutôt que le répertoire courant, utiliser les
[commandes du lot 1D](INTEGRITY.md).

## Lire et écrire une unité

Un fichier UTF-8 sans BOM, LF ou CRLF, déclare un module. Les identifiants
ASCII commencent par une lettre ou `_`, puis acceptent les chiffres.
Les commentaires `/* ... */` séparent les jetons et ne s'imbriquent pas.
Les noms sont sensibles à la casse ; les modules qui ne diffèrent que par
la casse sont refusés dans une même compilation.

Les modules sont fournis explicitement, dans un ordre quelconque. Seuls les
imports directs autorisent les accès qualifiés. Le frontal trie les modules
par dépendances, puis par nom entre unités disponibles. Un import absent,
dupliqué ou cyclique est une erreur. Les déclarations d'un même module sont
visibles après leur définition seulement. Pas de récursion ni de masquage.
Voir [Policy](examples/Policy.pdl) et [Stock](examples/Stock.pdl).

```text
module Quota;
import Policy;

const First: I32 = 0;

fn admitted(n: I32) -> Bool
  requires domain: n >= First;
  ensures decision: result = (n < Policy::Limit);
{
  bind below = n < Policy::Limit;
  below
}
```

`const` définit une valeur scalaire immuable calculée pendant la compilation.
Les paramètres sont de type `Bool` (`true`, `false`), `I32` (entiers décimaux
signés de −2 147 483 648 à 2 147 483 647) ou d'un type `record` déclaré.
`bind` introduit une valeur locale,
avec type déduit, visible dans la suite de l'expression. Les arguments sont
évalués de gauche à droite. Les deux branches d'un `if` ont le même type et
seule la branche sélectionnée est évaluée.

Sur la branche expérimentale du noyau, `iterate[n, initial, i, acc, step]`
est un parcours à nombre de pas fixé avant le premier pas. Dans `step`,
`i` est un I32 allant de zéro à `n - 1`, `acc` est l'état précédent,
et le résultat doit avoir le type de `initial`. Ni `i` ni `acc` ne sont
visibles dans `n` ou `initial`. Un compte négatif produit `ITERATE_COUNT` ;
un compte nul évalue `initial`, pas `step`. Les pas débitent le budget
commun de l'évaluateur ; un dépassement ne remet aucun résultat partiel.
Cette forme est interdite dans les contrats et constantes. Le lecteur
des profils de preuve actuels et le pilote ELF la refusent.

La même branche expérimentale propose `Vec[I32]` : `vec[...]` conserve
l'ordre, `vec_length[v]` donne le nombre d'éléments, `vec_get[v,i]` lit
à l'indice zéro-based ; `vec_push[v,x]` ajoute et `vec_set[v,i,x]`
remplace un élément dans un nouveau vecteur.
`VECTOR_INDEX` refuse les indices négatifs et hors longueur ;
`VECTOR_LIMIT` refuse plus de 8 192 éléments. Les opérations sont
réservées aux corps de fonctions. Les vecteurs ne sont pas comparables,
y compris dans les enregistrements. Les profils de preuve historiques
et le pilote ELF n'admettent pas ce nouveau type.

Un retour `Result<I32, Limit, Invalid>` autorise `ok` avec une charge I32,
ou `error(Limit)` et `error(Invalid)` sans charge. Le premier paramètre de
`Result` peut aussi être `Bool` ou un enregistrement. Dans ce fragment, les constructeurs prennent
leur type dans le retour déclaré de la fonction. `case` exige d'abord
`ok(bind nom)`, puis une branche pour chaque motif, une seule fois. Le nom
lié n'existe que dans la branche de succès. Voir [Demo](examples/Demo.pdl).

## 2A — enregistrements immuables

```text
module Depot;
record Ligne { quantite: I32, active: Bool }
record Stock { disponible: I32, reservee: Ligne }

fn quantite(s: Stock) -> I32
  ensures exacte: result = s.reservee.quantite;
{
  s.reservee.quantite
}
```

Placer les déclarations `record` après les imports et avant `const` et `fn`.
Un module peut ne déclarer que des types. `record` est contextuel à cette
position. Un type a au moins un champ nommé, sans doublon, de type `I32`,
`Bool` ou enregistrement déjà défini. Utiliser `Module::Nom` pour un type
d'un autre module directement importé. Les références en avant et les cycles
sont refusés. Un nom de type ne peut pas masquer une autre déclaration du
module. Le schéma développé est limité à 64 nœuds (enregistrements et
feuilles, racine comprise). Le budget des preuves est distinct.

Construire une valeur avec `Ligne { active: true, quantite: 2 }`. Donner
tous les champs exactement une fois, sans champ supplémentaire. Les expressions
sont évaluées de gauche à droite dans l'ordre écrit, avant toute projection.
Les valeurs sont ensuite rangées dans l'ordre de déclaration. Le point
sélectionne un champ et se lie avant les opérateurs. Les littéraux, projections,
`=` et `!=` sont utilisables dans le corps et les contrats. L'égalité compare
tous les champs récursivement **entre valeurs d'un même type nommé**.
Deux déclarations distinctes de même forme ne sont pas interchangeables.

Dans `run`, passer un littéral fermé par argument, par exemple
`'Depot::Stock{disponible:10,reservee:Depot::Ligne{quantite:2,active:true}}'`.
Les valeurs des champs sont des littéraux, pas des expressions à exécuter.
Le rendu emploie les noms qualifiés et l'ordre de déclaration. `Result`
reste un type de retour, pas un champ ni un paramètre. Pas d'affectation,
d'état partagé, de transition, d'invariant ni de collection en 2A.

## 2E — tables immuables de capacité 2

```text
module Temoin;
record Paire { quantite: I32, titulaire: I32 }
table T[2] of Paire;

fn vide() -> T { table_empty[T] }
fn lire(t: T, k: I32) -> Result<Paire, Absent>
  ensures exacte: result = table_get[t, k];
{ table_get[t, k] }
fn inserer(t: T, k: I32, q: I32, h: I32) -> Result<T, Doublon, Pleine>
{ table_insert[t, k, q, h] }
fn retirer(t: T, k: I32) -> Result<T, Absent>
{ table_remove[t, k] }
```

Les déclarations `table` suivent les imports et les enregistrements et
précèdent les constantes et les fonctions. Seul le jeton `2` est admis.
La charge est un enregistrement nominal déjà déclaré, avec exactement
`quantite: I32` puis `titulaire: I32`. L'accès hors module est qualifié
et exige un import direct. Une table est admise en paramètre, retour,
liaison locale ou charge de `Result`, mais pas en champ d'enregistrement,
en charge d'une autre table ni en type de constante. `table`, `of` et les
noms des quatre primitives restent contextuels : seuls les crochets
introduisent une primitive dans une expression.

La lecture distingue une clé absente d'une paire `(0,0)`. L'insertion
n'écrase rien et vérifie le doublon avant la capacité. Le retrait d'une
clé présente libère une place. Un refus est un `Result.error` sans charge ;
la table d'entrée ne change jamais. Les primitives sont pures et utilisables
dans les clauses et le corps, pas dans les constantes. Les arguments
s'évaluent de gauche à droite. L'égalité exige le même type nominal et
compare les associations, titulaire compris ; aucun ordre entre tables
n'est défini.

`run` accepte des arguments fermés comme `Temoin::T[-1:(0,0),1:(2,7)]`
ou `Temoin::T[]`, avec le nom qualifié exact. Les trois nombres sont des
I32 décimaux. La saisie est normalisée par ordre signé des clés ; doublon,
surplus, expression ou virgule finale sont refusés. Il n'y a pas de littéral
de table peuplée dans le source. Le budget partagé reste de 100 000 visites :
les primitives et l'égalité comptent aussi les entrées inspectées, comparées
ou écrites. `EVAL_LIMIT` est distinct d'un refus métier.

Une déclaration de table, même inutilisée, sélectionne la capture `2E.1`
et le JSON `1.3` pour la bibliothèque. Le rendu K/2 ajoute les déclarations
de tables après les enregistrements ; les valeurs JSON exposent les seules
entrées présentes. Sans table, les profils historiques sont conservés.
Le profil de preuve `2.3` relève du lecteur indépendant : compilation,
exécution et capture n'établissent aucune preuve. `diff` et `mutations`
refusent les bibliothèques à tables ; les références signées ne sont pas
activées pour ce profil. Aucun raccordement au stock n'est effectué.

## Contrats et calcul

`requires` est une précondition de l'appel, `ensures` une postcondition. Une
clause possède une étiquette unique dans sa fonction et une expression `Bool`.
`result` n'est visible que dans les postconditions. Les clauses et constantes
ne peuvent pas appeler de fonctions. Les fonctions peuvent appeler les
opérations précédemment définies ; chaque appel contrôle ses propres clauses.

Par priorité décroissante : `not`, puis `+` et `-` associatifs à gauche,
puis `=`, `!=`, `<`, `>`, `<=`, `>=`, enfin `and`, `or`, `implies`.
Un signe moins préfixé n'est admis que pour un littéral entier. Les
comparaisons ne se chaînent pas. Parenthéser les connecteurs différents
et les implications imbriquées. `and` et `or` évaluent les deux côtés ;
`implies` n'évalue la conséquence que si la prémisse est vraie.

Chaque opération I32 évaluée contrôle ses bornes, **même dans un contrat**.
Les dépassements ne sont pas des erreurs métier. `as_int` convertit
explicitement I32 en entier mathématique uniquement dans la logique.
Il n'y a pas de conversion numérique implicite.

## Sorties et limites

La vue `pendula-k/2 proof=none` montre les types, les noms globaux résolus,
les corps, les valeurs des constantes et les clauses parenthésées. Les noms
locaux sont relatifs à leur fonction et à leurs liaisons. Les emplacements
sont conservés dans l'arbre pour les diagnostics et omis du rendu afin que
le chemin, les commentaires et les fins de ligne ne changent pas la vue.
Ce format lisible n'est ni un certificat ni un format de chargement stable.

Une erreur de lecture, de résolution, de type, de précondition, de calcul
ou de postcondition produit un statut non nul et un diagnostic sur la sortie
d'erreur en mode texte. Avec `--format json`, le [rapport](DIAGNOSTICS.md)
est écrit sur la sortie standard, même en cas d'erreur traitée.
Les positions sont comptées à partir de 1 en caractères, tabulation
comprise. Une erreur métier telle que `error(Insufficient)` est au contraire
un retour normal. L'évaluateur limite chaque calcul de constante et chaque
appel racine à 100 000 visites de nœuds, sous-appels et clauses compris.
`EVAL_LIMIT` ne démontre pas la divergence du programme.

`compile` type les clauses, mais ne démontre ni leur cohérence, ni leur force,
ni leur respect pour toutes les entrées. `run` ne contrôle que l'appel demandé.
Le [lot 1E](PROOF.md) traite séparément ces propriétés sur les instantanés
K/2. La quantification sur les entrées admises y est implicite. Ni la
correction générale du frontal ni celle de binaires applicatifs ne sont établies.

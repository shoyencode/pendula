# Pendula Proof — preuve locale du modèle K/2

`prove` construit des justifications à partir d'un instantané `.pds`, les
enregistre comme **données** dans un nouveau `.pcert`, puis les fait contrôler.
`verify` reprend le contrôle sans relancer la recherche. `Verify.lean` est
l'entrée indépendante : elle n'importe ni `Main.lean` ni le moteur `Search`.
La portée est la bibliothèque entière, imports compris.

Depuis le lot 1F, les [diagnostics et options de présentation](DIAGNOSTICS.md)
sont communs au frontal et au contrôleur indépendant. Les certificats 1E
restent utilisables. Le mode court `verify` exige une sélection explicite
dans `pendula.verify.json` ; il ne devine jamais le dernier paquet.

## Une même implémentation, deux garanties différentes

Dans [Demo](examples/Demo.pdl), `incrementOrKeep` exige seulement que la
sortie ne soit pas inférieure à l'entrée. Pour 0, le contrat permet 0 **et** 1.
Le corps renvoie bien 1. Le diagnostic `NON_UNIQUE` porte sur ce que le
contrat autorise, pas sur deux exécutions différentes de ce corps.

Dans [Precise](examples-precise/Precise.pdl), le corps est le même. Deux
clauses exigent en plus de conserver la borne haute et de rendre le successeur
dans tous les autres cas. L'implication ne calcule pas le successeur à la
borne haute. La variante se trouve dans un dossier distinct pour que le
profil strict puisse être établi sans exclure une fonction de la candidature.

| Dossier | Respect des clauses par le corps | Unicité | Décision stricte locale |
|---|---|---|---|
| `examples` | Prouvé pour les quatre fonctions | Réfutée pour `Demo::incrementOrKeep` | `REFUTED` |
| `examples-precise` | Prouvé pour les deux fonctions | Prouvée | `PROVED` |

## Produire et rejouer

Partir d'une installation de confiance de Lean 4.37.1 et de Pendula.
Les [instructions de construction](README.md) indiquent les chemins pour
Windows x64 et Ubuntu x64 sous WSL 2. Utiliser **la racine de cette installation**
comme répertoire courant, pas un projet fourni par l'auteur du certificat.
Les sources à contrôler forment un dossier plat de fichiers `.pdl`. Garder
le paquet et le certificat en dehors de ce dossier.

### Windows, exemple volontairement trop faible

```powershell
$pkg = lake env lean --run Main.lean snapshot examples .
if ($LASTEXITCODE -ne 0) { throw 'Capture impossible' }
lake env lean --run Main.lean prove $pkg original.pcert examples
$LASTEXITCODE
lake env lean --run Verify.lean $pkg original.pcert examples
$LASTEXITCODE
```

Les deux dernières opérations doivent chacune rendre **1** avec
`NON_UNIQUE` et `strict=REFUTED`. Le fichier conserve le témoin et les
preuves valides des autres obligations. Son existence n'est pas un succès.
Pour essayer la variante stricte, remplacer `examples` par `examples-precise`
et choisir un autre nom de certificat. La sortie n'est jamais écrasée.

### Ubuntu, variante précise

```sh
p=.lake/build/bin/pendula
pkg=$("$p" snapshot examples-precise .) &&
"$p" prove "$pkg" precise.pcert examples-precise &&
"$p" verify "$pkg" precise.pcert examples-precise
```

### Rejeu indépendant, y compris d'un hôte vers l'autre

Transférer le `.pds` **sans le renommer**, le `.pcert` et une copie exacte
des sources attendues, sans conversion LF/CRLF. Ne jamais prendre les objets
Lean du producteur pour environnement de confiance. Le contrôleur a besoin
des modules du frontal, de l'instantané, de la preuve et des diagnostics.
Ni `Search.lean` ni `Comparison.lean` ne sont nécessaires.
Depuis sa propre racine de confiance, il suffit de construire le sous-ensemble
correspondant puis de lancer, avec les chemins réels :

```text
lake --rehash build +Pendula.Command
lake env lean -DwarningAsError=true --run Verify.lean SNAPSHOT.pds DOSSIER.pcert SOURCE_DIR --verbose
```

Le lecteur vérifie la fraîcheur des sources avant et après le rejeu. Seuls
un statut 0 et une conclusion `K/2 strict=PROVED` avec les identités attendues
établissent le profil strict local. En mode détaillé ou JSON, les empreintes `snapshot` et `subject`
doivent concorder entre les hôtes ; le champ `host` identifie le contrôleur.
Le `.pcert` du [démonstrateur K/1](PROFILE.md) n'est pas interchangeable.

## Lecture des résultats

| Statut du processus | Signification |
|---|---|
| 0 — `PROVED` | Pour chaque fonction, le noyau a accepté les quatre obligations et leur composition. |
| 1 — `REFUTED` | Une exigence stricte est contredite : domaine vide, faute ou non-unicité, par exemple. Consulter la ligne de la fonction. |
| 2 — `INDETERMINATE` | Justification manquante, limite, outil absent, entrées périmées ou désaccord des évaluateurs. Aucun succès strict. |
| 3 — `CERT_REJECTED` | Dossier de preuve invalide, mauvais sujet, inventaire incomplet ou terme rejeté. Cela ne réfute pas le programme. |

Une interruption ou une sortie manquante ne vaut jamais succès. Une
réfutation contrôlée d'une exigence suffit à refuser le profil, même si une
autre question reste ouverte. Un certificat invalide interrompt le contrôle :
aucun rapport favorable partiel n'est publié.

| Champ ou diagnostic | Question et interprétation |
|---|---|
| `domain` | Une entrée typée admissible existe-t-elle ? `EMPTY_DOMAIN` bloque une preuve par vacuité. `UNDEFINED_PRE` indique une faute dans l'évaluation des préconditions. |
| `execution` | Les préconditions sont-elles définies et le corps retourne-t-il, sur toute entrée admise, une valeur ou erreur déclarée respectant les postconditions ? Cela inclut les appels et les bornes des calculs intermédiaires. |
| `defined` | Les postconditions sont-elles évaluables sur les issues typées candidates dans l'ordre des clauses ? `UNDEFINED_POST` indique une faute de calcul dans une clause. |
| `unique` | Le contrat seul exclut-il deux issues distinctes pour une même entrée ? `AT_MOST_ONE` ne prouve pas l'existence d'une issue. |
| `VACUOUS`, `CONDITIONAL` | La propriété universelle ne suffit pas : le domaine est vide ou son habitabilité n'est pas établie. |
| `counterexample.allowedResults` | Pour l'entrée qui met en défaut le corps, une autre réponse peut être autorisée. Elle est contrôlée sans appeler le corps. Pour une non-unicité, deux réponses sont fournies. |
| `CONTRADICTORY_POST` | Pour l'entrée admissible affichée, aucune issue typée ne satisfait le contrat et les clauses sont définies. Ce diagnostic est plus fort qu'un échec du corps. |
| `OPEN` | Obligation sans terme : nombre de paramètres, expansion en branches ou recherche non concluante. |

## Frontière de confiance et fonctionnement

1. **Lecture.** À partir du paquet fermé, le frontal reconstruit K/2. Le
   [second lecteur](Pendula/Proof/Reader.lean) vérifie chaque déclaration, nom
   résolu, type, appel, branche et clause contre l'arbre syntaxique. Les
   constantes sont réévaluées. La liste des fonctions à contrôler ne vient
   jamais du certificat.
2. **Sens.** La [sémantique de référence](Pendula/Proof/Semantics.lean)
   développe les appels acycliques, y compris les obligations de l'appelé.
   Elle représente les chemins par des choix, exclusions, fautes et retours.
   Les contrôles des postconditions précèdent le retour du corps. Les deux
   issues utilisées pour l'unicité sont indépendantes et ne consultent pas
   le corps. Les entiers I32 sont décalés de 2³¹ vers les naturels ; un
   calcul signé est représenté par la différence de deux sommes linéaires.
   Les opérations I32 contrôlent leur plage ; `as_int` lève cette contrainte
   uniquement pour les opérations logiques explicitement élargies.
3. **Recherche non fiable.** [Search](Pendula/Proof/Search.lean) cherche
   une affectation ou élimine des variables par combinaisons positives de
   bornes. Ne pas trouver d'affectation entière ne justifie pas à lui seul
   l'impossibilité. Sur un échec d'exécution, l'assistant fixe les entrées
   témoins et cherche séparément une réponse autorisée.
4. **Certificat inerte.** JSON canonique versionné, identités du paquet et
   du sujet, puis un enregistrement par fonction. Chaque réponse contient
   des naturels décrivant une affectation ou des poids par branche, ou un
   marqueur d'inconnu. Aucun script, greffon, chemin de module, axiome ou
   terme Lean libre n'est accepté. Les étiquettes de clauses et les diagnostics
   sont reconstruits, pas recopiés d'une réponse du producteur.
5. **Contrôle.** Pour exclure une branche, les poids produisent une inégalité
   impossible : le terme constant de gauche est strictement supérieur à
   celui de droite et chacun de ses coefficients est au moins aussi grand.
   Les variables sont naturelles. [Logic](Pendula/Proof/Logic.lean) démontre
   que couvrir toutes les branches ainsi exclut tout témoin. Le
   [noyau Lean](Pendula/Proof/Kernel.lean) doit réduire les conditions des
   termes reconstruits et accepter les conclusions du [modèle](Pendula/Proof/Model.lean)
   jusqu'à `Model.Strict`. Les dépendances axiomatiques de chaque déclaration
   sont contrôlées ; la liste doit être vide. Les témoins sont aussi rejoués
   dans l'évaluateur concret K/2.

Lors de contrôles successifs dans un même processus, le noyau ne charge
qu'une fois les modules du modèle de confiance. Chaque preuve repart de
cette base immuable, sans réutiliser les déclarations d'une autre preuve,
les sources, les témoins ni les verdicts. Un changement de chemins d'import
interrompt le contrôle. Relancer le processus après mise à jour du contrôleur.

**Ce qui reste supposé.** `Model.Strict` porte sur la représentation
symbolique reconstruite. L'analyse syntaxique commune, le lecteur, la
traduction vers ce modèle, la correspondance des valeurs, la réification des
données, les modules Lean installés, le noyau et l'environnement hôte restent
de confiance. Il n'existe pas de preuve générale de la fidélité du frontal,
de l'évaluateur concret ou d'un binaire. Une liste vide d'axiomes ne les
rend pas infaillibles. Le même noyau est utilisé sur les deux hôtes.

## Enregistrements et versions des preuves

Les bibliothèques qui déclarent un `record` utilisent le profil 2.2
`pendula-proof/2.2:library:strict:records:axioms=none`. Les unités historiques
sans enregistrement gardent le profil 2.1. Le contrôleur impose la version de
la bibliothèque : remplacer la version dans le certificat ne suffit pas.

Le second lecteur reconstruit les types nominaux et les champs à partir des
déclarations, y compris ceux des modules importés. Il contrôle le nom et le
type de chaque champ construit ou sélectionné. La preuve de l'unicité compare
deux résultats indépendants, **tous les champs compris**. Une garantie qui
fixe la quantité mais oublie un booléen peut laisser passer deux valeurs.
Pour un `Result`, deux erreurs du même motif sont égales indépendamment des
emplacements inutilisés de leur charge.

**Limites communes.** La recherche est incomplète. Par opération :
4 096 étapes de développement et de comptage symboliques, 32 emplacements
au total. Chaque feuille I32 ou Bool occupe un emplacement dans l'ordre
des champs déclarés, en profondeur. Une issue `Result` ajoute une étiquette
après la charge. Réserver deux blocs de sortie distincts, chacun d'au moins
deux emplacements. Par question : 8 192 nœuds de
formule pour l'expansion, 256 branches et 96 inégalités par branche.
L'élimination limite les produits de bornes à 1 024 par variable et le
contrôleur limite la somme des poids à 256 par branche. Taille maximale du
certificat : 1 Mio. Chaque déclaration contrôlée a un budget de 20 000 000
de battements internes et une profondeur de 4 096. Ces bornes ne sont ni
une garantie de durée ni un plafond de mémoire de tout le processus.

## Tables bornées et profil 2.3

Une déclaration de table, même inutilisée ou importée, sélectionne
`pendula-proof/2.3:library:strict:tables:axioms=none` pour toute la bibliothèque
(capture `2E.1`). Le lecteur reconstruit lui-même le nom qualifié, la capacité
2, la charge nominale et ses champs `quantite: I32, titulaire: I32` dans cet
ordre, ainsi que les types et arités des quatre primitives. Une table ne peut
pas être un champ ou une constante. Il n'y a pas de repli sur 2.1 ou 2.2.

Le bloc de sept emplacements contient la longueur naturelle, suivie de deux
triplets `(clé, quantité, titulaire)` d'I32 biaisés. La longueur sélectionne
le préfixe présent : les clés y sont strictement croissantes en ordre signé.
Chaque I32 inutilisé encode zéro (`2147483648`), sans servir de sentinelle.
Une paire nulle associée à la clé zéro est donc présente quand la longueur
vaut 1. La validité du bloc précède les préconditions de l'entrée ; chaque
candidat est lui aussi contraint par son propre type. Dans un `Result`, le
tag suit la charge ; `0` signifie succès. Une erreur n'interprète pas les
emplacements inutilisés d'une charge table.

La lecture distingue présence et absence ; l'insertion teste le doublon
avant la saturation, sans écrasement ; le retrait compacte et remet à zéro
le suffixe. L'égalité d'une même table nominale compare la longueur et les
associations présentes, y compris les titulaires. Les clauses des wrappers
spécifient leur résultat par rapport à ces primitives ; leur preuve ne
démontre pas indépendamment la fidélité des primitives au besoin.

`TestTables.lean` produit puis rejoue séparément une preuve stricte qui
distingue `Doublon` de `Pleine`, et une réfutation dont le témoin de lecture
est revérifié par l'évaluateur concret. Ces sondes vérifient des comportements
ciblés ; elles ne ferment aucune des six unicités du témoin
[`examples-tables`](examples-tables/Temoin.pdl), qui reste indéterminé.

Les signatures minimales de lecture, insertion et retrait utilisent
respectivement 14, 26 et 24 emplacements. À 32 emplacements la largeur est
admise, sans garantie de fermeture. Au-delà, les obligations restent
ouvertes (`INPUT_LIMIT`, code 2) : le rejeu refuse aussi les justifications
`.closed`, pas seulement les témoins. Un bloc table interprété hors invariant
est un `CERT_REJECTED` de raison `TABLE_WITNESS` (code 3), distinct d'une
forme de vecteur invalide (`WITNESS_SHAPE`) et d'un désaccord avec l'évaluateur
après décodage. `diff` et `mutations` refusent une bibliothèque à tables
(`TABLE_COMPARISON_UNSUPPORTED`, code 2).

**Pas de publication.** Les commandes de preuve annoncent
`approval=unchecked publication=NO`. La [référence OpenSSH](INTEGRITY.md)
reste une décision distincte. Ni le certificat ni l'approbation ne remplacent
l'autre ; aucun des deux n'établit la conformité au besoin métier non écrit.

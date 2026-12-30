# Rejeu des branches — expérience K/2

`examples-noyau/TestNoyauBranches.lean` rejoue les preuves de fermeture
sur les branches reconstruites par le frontal et le modèle existants.
Les additions et comparaisons passent par `NoyauNat` via l'évaluateur
Pendula ; Lean gère le parcours, le format de données, l'encodage des
opérandes et l'oracle de référence. La pondération d'un chiffre est
effectuée en Pendula avec `iterate`, et l'hôte combine ensuite
les lignes pondérées. Toute
divergence, arrivée hors domaine ou erreur d'évaluation arrête l'essai.

Pour exclure une branche, Lean extrait les colonnes de biais et de
coefficients et les encode en vecteurs de chiffres. `Colonnes.pdl`
revalide la forme et le budget des poids, parcourt les lignes, somme
les deux côtés et décide de l'ordre pour chaque colonne en Pendula.
Lean choisit les colonnes à examiner et combine les résultats ; le
modèle original distingue un coefficient droit présent d'un coefficient
absent, même si sa valeur est zéro. Le banc conserve cette distinction.

```sh
lake --no-cache build +Pendula.PilotCommand +Pendula.Proof.Replay
lake --no-cache env lean -DwarningAsError=true --run \
  examples-noyau/TestNoyauBranches.lean SNAPSHOT CERTIFICATE SOURCES
```

Le banc garde le parcours des formules et les bits des multiplicateurs
côté Lean pour la préparation des données. Pour les témoins, le pilote
traduit la formule en instructions locales et conserve les atomes
dans l'ordre de traduction, sans les évaluer. Le circuit Pendula avance
par lots de 32 pas au plus, avec un résultat partiel, des sauts en
avant et une demande de calcul à chaque atome atteint. Le moteur hôte
contrôle la forme et la progression de la reprise, puis fournit le
résultat demandé, lui-même calculé par les primitives Pendula. Les
atomes sautés ne sont pas calculés, mais leur traduction est toujours
débitée. Le programme et ses références ne viennent pas du certificat.
Le vecteur d'instructions est décodé une seule fois par témoin.
L'hôte limite chaque lot à la première instruction d'atome dans
l'ordre du vecteur (si elle est à moins de 32 pas) ; cela raccourcit
le lot sans décider du chemin pris. Un saut peut encore terminer
un lot avant son terme. Les plafonds restent ceux du pilote, sans
équivalence établie avec les pas du noyau Lean.
Ce protocole ne démontre ni l'équivalence avec `Formula.eval` ni
l'égalité de coût avec le noyau Lean. Les obligations
ouvertes restent ouvertes. Le banc ne remplace pas `Verify.lean` et ne
constitue pas un second noyau indépendant.

`Temoin.pdl` calcule le produit scalaire de chaque membre d'une
inégalité : le pilote passe les chiffres du biais et des coefficients
et les bits de la valuation. Les parcours de termes, produits et
cumuls s'exécutent en Pendula. Lean prépare les opérandes appariés
(comme `Lin.dot`, les entrées non appariées ne contribuent pas).
La preuve de correspondance entre cette préparation, le programme
exécuté et `Formula.eval` reste à établir.

L'arithmétique du banc décompose les naturels en listes de chiffres en
base `1073741824`, du poids faible au poids fort. Les primitives Pendula
calculent chaque somme, retenue et comparaison de chiffres ; Lean
effectue la décomposition, la recomposition et le parcours. Chaque somme
locale tient dans un I32, y compris la retenue. Le produit par doubles
successifs n'a plus de plafond de 60 bits. Cela n'établit ni une borne de
coût du nouveau chemin ni un portage du parcours en Pendula.

Avec `Vec[I32]`, `Somme.pdl` effectue désormais le parcours d'addition
et la propagation des retenues dans Pendula. `infOuEgal` parcourt
les deux vecteurs du chiffre faible au chiffre fort : le dernier
écart fixe l'ordre, même avec des zéros en fin. Lean fournit et
recompose les chiffres. Le parcours appelle `NoyauNat::ordreSuivant`,
prouvé en K/2 pour le signe et le refus d'un chiffre invalide.
Le budget de chaque invocation et la capacité
de 8 192 chiffres restent des limites expérimentales ; atteindre
l'une d'elles ne permet aucune conclusion positive. `produit` porte
aussi le parcours des bits du poids dans Pendula, avec sommes et
doubles exacts. Lean fournit les bits (poids faible d'abord) et
les chiffres ; le parcours des formules reste côté hôte.

Sur Ubuntu x86-64/WSL 2 hors réseau, les quatre captures J5 ont donné
respectivement 190, 371, 80 et 218 branches concordantes (34 exclusions
de formules, 859 branches). Les 5 contre-épreuves du banc incluent un
poids absent, un poids hors budget, des cumuls de part et d'autre de
l'ancienne borne de 60 bits, et une combinaison de poids nul qui n'exclut
rien.

Les 16 témoins et les 10 états ouverts du corpus ont été retrouvés
sans changer les captures ni les certificats. Le contrôle de limites
des témoins couvre aussi le produit exact autour et au-delà de l'ancienne
borne, le court-circuit, la longueur et la plage de la valuation. Le
certificat scalaire qui demandait 60 doubles d'un naturel constant est
rejoué avec le même rapport `PROVED` que le lecteur officiel.

L'opération expérimentale `iterate` n'entre pas dans les profils
d'exécution symbolique historiques. Elle sert à `Ponderation.pdl`,
séparé des modules certifiés. La pondération est calculée par
additions avec retenue : pour un chiffre inférieur à la base et un
poids au plus 256, les chiffres bas restent en I32 et la retenue
finale est au plus 256. La transition `NoyauNat::poidsSuivant` appelée
par ce parcours est `PROVED` par fonction dans le profil K/2 des
enregistrements. Son contrat décrit le prochain chiffre et la
retenue au moyen d'une somme exacte. `scaledDigitsSpec` démontre
dans le modèle que les tours successifs, puis les passages d'un
chiffre au suivant, calculent le produit pondéré plus la retenue
initiale. Le banc contrôle 35 produits multi-chiffres,
la retenue maximale et trois entrées invalides. Ce n'est pas une
preuve de la correspondance du parcours complet.

`Decision.pdl` porte la combinaison des quatre états qui rend une
fonction stricte. Elle reçoit uniquement les états dont le banc vient de
contrôler les justifications, jamais des états libres d'un producteur.
Le banc parcourt les 81 combinaisons et compare ensuite ce booléen
au vrai `Kernel.replay` pour chaque fonction des quatre sujets.
Une extension du banc produit aussi les rapports avec le même lecteur
et le même contrôle des diagnostics, puis compare les objets JSON
détaillés complets. Le point d'appel `replayWith` n'est utilisé par le
CLI qu'avec le noyau Lean ; le prototype ne prend aucune décision
publique. Les rapports expérimentaux partagent la reconstruction et la
restitution officielles, ils ne constituent pas une seconde chaîne.

Le banc traduit les variantes typées des justifications en quatre
booléens (domaine habité et trois fermetures). `strict` n'accepte
plus d'étiquettes entières libres. Cela permet de rejouer un
certificat strict pour cette fonction et les trois autres fonctions
de `Decision.pdl`. `addDigit` et `compareDigit` sont `PROVED` dans
le rapport de `Naturels.pdl` ; la bibliothèque ne l'est pas dans
son ensemble, car ses anciens exemples I32 ne spécifient pas une
réponse unique. Les preuves restent sur K/2 et ne couvrent ni la
traduction des booléens par l'hôte ni le déroulé global du pilote.

Les transitions élémentaires (négation, décision d'évaluer l'opérande
droit et combinaison du biais strict avec la domination) sont aussi
exécutées en Pendula. Les tables de vérité complètes et les six rapports
du corpus concordent. Lean conserve le parcours des structures.

## Lecteur pilote sans recours au noyau de Lean pour le verdict

L'entrée de candidature est distincte du banc de comparaison :

```sh
lake --no-cache build +Pendula.PilotCommand
lake --no-cache env lean --run VerifyPendula.lean verify SNAPSHOT CERTIFICATE SOURCES
lake --no-cache env lean --run VerifyPendula.lean diff BASE.pds NEW.pds
lake --no-cache env lean --run VerifyPendula.lean mutations BASE.pds MUTANT_DIR
```

Elle exige les chemins explicites et émet du JSON détaillé.
`Pendula.Proof.Pilot` contient le contrôle ; ni ce module ni l'entrée
de candidature n'importent `Pendula.Proof.Kernel`. Ils partagent le
lecteur, la comparaison et le rendu communs. Lean reste nécessaire
pour l'hôte et l'évaluateur. Le chemin public `Verify.lean` garde sa sélection de
configuration et son moteur officiels. Les anciens modes `--pilot*`
du banc appellent la même entrée de candidature.

Pour le rejeu, le candidat utilise `verifyWith` :
fraîcheur, décodage et restitution restent partagés, mais le contrôle
des preuves du chemin pilote ne lance ni `Kernel.environment`, ni
`Kernel.replay`, ni l'oracle du banc. Les trois chemins restent les
seules entrées utilisateur. Exécuter depuis la racine de la copie de
développement. Le lanceur contient le nom et le SHA-256 de chacun des
neuf modules Pendula ; il vérifie les octets UTF-8 lus avant de
compiler ces mêmes octets en mémoire. Un écart (`K2_PILOT_SOURCE`),
un fichier illisible ou une révision de Lean différente arrête le
pilote avant le rejeu. Utiliser une archive locale Git sans conversion
de fins de ligne. Un changement voulu d'un module impose de réexaminer
ses propriétés et son empreinte dans le lanceur.

Ce verrou protège la sélection des sources à condition de partir d'un
lanceur de confiance. Il ne protège pas le lanceur lui-même, n'atteste
pas les objets Lean chargés et ne vaut ni approbation ni réception R6.
Ne pas traiter ce banc comme un vérificateur distribué.

Sur les cas de référence, les faits du JSON et les codes du chemin pilote
correspondent au lecteur officiel. Les hypothèses et les limites
décrivent le moteur réellement utilisé, pas une parité entre moteurs.
Certificat mal formé
et source périmée restent refusés. Des parcours, l'interpréteur, la
reconstruction du modèle et le rendu restent en Lean. Le coût global,
la solidité source-vers-exécution et la parité des refus propres au
noyau (y compris les budgets) ne sont pas établis. Le CLI officiel
et `Verify.lean` gardent le noyau Lean ; aucun repli implicite n'est
utilisé dans le chemin pilote.

Le pilote conserve le plafond de 1 000 000 unités pour les appels aux
primitives et la préparation des noeuds du circuit (`PRIMITIVE_CALLS`).
Il limite aussi l'évaluation à 20 000 000 de visites cumulées
(`PILOT_STEPS`), sans relever le plafond de 100 000 par invocation
(`EVAL_LIMIT`). Les compteurs couvrent toutes les obligations et la
décision, et sont aussi partagés par les contrôles d'un même `diff` ou
`mutations`. Un dépassement arrête le pilote avec `K2_PILOT_LIMIT` / 2,
sans verdict de preuve ni repli sur Lean. Le banc rejoue au nombre
exact de visites mesuré puis vérifie le refus avec une visite de moins.
Le plafond cumulé est expérimental : il peut produire de nouveaux
refus, ne décompte pas l'ensemble du travail de l'hôte et ne borne ni
le temps ni la mémoire. Les visites ne sont pas les pas du noyau Lean.
Dans le JSON du pilote, `pilotVisits`, `pilotVisitsPerCall` et
`pilotWorkItems` nomment ces compteurs, même pour un arrêt sans
rapport de preuve. `pilotFormulaDepth` et `pilotVectorItems` décrivent
les deux bornes de préparation. Le lecteur officiel continue à
émettre `kernelSteps` et `kernelDepth` avec ses hypothèses habituelles.

## Lemmes du modèle, hors du lecteur

`examples-noyau/LemmesNoyau.lean` vérifie la retenue et sa composition,
la fidélité de l'ordre d'un chiffre et la contradiction de branche
dans le modèle. `addDigitsExact` étend le résultat à deux listes
de longueurs arbitraires, y compris de tailles différentes.
`addDigitsSpec` prouve aussi que la somme respecte la borne de chaque
chiffre. `productDigitsSpec` compose ces propriétés pour le produit par
bits, avec un cumul initial quelconque. Dans le lanceur, `digitsSpec`
prouve directement que son encodage suivi de son décodage rend le
naturel initial et n'émet aucun chiffre hors base. Ces résultats
ne couvrent pas la capacité des vecteurs ou l'exécution des opérations
sur ces vecteurs en Pendula. `bitsLEExact` justifie l'encodage binaire
utilisé par le lanceur : avec assez de bits, le décodage restitue le
naturel initial. Ce nombre est suffisant pour chaque valuation admise
sur 32 bits et pour le produit utilisant la longueur calculée par
`log2`. `digitBlockValue` et `valuationBlockValue` établissent
aussi que chaque tranche du tampon préparé par l'hôte restitue son
opérande, aux décalages `i * largeur` et `i * 32`. La largeur
calculée couvre toutes les lignes et le remplissage par des zéros
de poids fort ne change aucune valeur. `Colonnes.pdl` et `Temoin.pdl`
appellent `NoyauBlocs::fin` pour contrôler la plage avant de lire
un bloc et pour avancer au bloc suivant. Son contrat scalaire fixe
la fin ou impose un refus, même pour des arguments I32 extrêmes.
`blockOffsets` relie l'avancement au décalage du bloc à l'indice
suivant dans le modèle : tout indice interne est strictement avant
la fin vérifiée. Il reste à relier à cette règle l'exécution des
boucles et le retrait des zéros de poids fort par `Temoin.pdl`.
`compareDigitsLe` relie le parcours d'ordre abstrait au naturel
reconstitué, même avec des longueurs inégales : un chiffre de poids
fort différent domine toutes les positions précédentes ; si les
chiffres forts sont égaux, l'ordre précédent est conservé. La règle
est la composition mathématique, pas une preuve du chemin `iterate`.
Les lemmes arithmétiques dépendent de `propext`,
`Classical.choice` et `Quot.sound` ; la règle de branche ne dépend
d'aucun axiome. Ces déclarations ne sont ni chargées par le vérificateur,
ni des certificats K/2, ni une preuve de correspondance entre le modèle
Lean et le code Pendula exécuté.

`excludeByColumns` justifie directement le test par colonnes dans le
modèle. Pour toute valuation naturelle, si le biais gauche pondéré
est strictement supérieur, si les coefficients gauches pondérés
dominent jusqu'à la largeur droite et si cette largeur couvre toutes
les lignes droites de poids non nul, les lignes ne peuvent pas toutes
être vraies. Hors de la largeur droite, la somme pondérée droite est
nulle, y compris si une ligne de poids nul est plus longue. Ce résultat
est une implication. `Formula.checkSingletonColumns` établit en plus
l'équivalence exacte avec le test historique d'une branche : le biais
est strictement supérieur à gauche, la largeur droite ne dépasse pas
la largeur gauche et les sommes gauches dominent sur chaque colonne
droite. Seules les lignes de poids non nul contribuent à la largeur.
Ainsi un coefficient nul présent à droite reste distinct d'un
coefficient absent à gauche. `Formula.checkColumns` étend
l'équivalence à toutes les branches : la liste des poids doit avoir
une entrée par branche et chaque paire doit satisfaire ce critère.
Les preuves portent sur le modèle ;
elles ne relient pas les sommes, l'ordre et la largeur calculés par
l'exécution Pendula à leurs valeurs mathématiques.

`circuitValue` démontre que le circuit abstrait à sauts en avant
rend exactement `Formula.eval`. La preuve est valable devant une
suite arbitraire d'instructions : le circuit de la sous-formule
laisse une valeur et le saut pris écarte le bloc droit entier. Les
atomes abstraits portent directement leur ligne. `compileFormulaLayout`
prouve sur le compilateur effectivement appelé qu'une traduction
acceptée produit l'agencement attendu des opcodes, avec le
déplacement calculé sur la longueur du bloc droit, et ajoute les
lignes de la formule dans leur ordre. `compiledAtomCodes` établit
que les opcodes négatifs énumèrent exactement les indices de
cette table, sans trou ni répétition d'indice. Ces résultats ne
prouvent pas l'exécution des opcodes, les reprises par lots ni le
calcul du résultat d'un atome.

Le circuit exécuté appelle `Opcodes.pdl`. Les trois fonctions
`indiceAtome`, `cible` et `saute` sont prouvées dans le profil K/2
existant : dans leurs domaines respectifs, l'indice inverse l'encodage
négatif, la cible ajoute le bon déplacement et le saut respecte la
polarité. Le pilote appelle également `demande`, `pile` et `branche` :
leurs contrats fixent l'état complet rendu, notamment la continuation
après demande, la négation et le refus d'une cible invalide même
si le saut ne serait pas pris. Pour refaire ce contrôle, capturer `Opcodes.pdl` seul,
produire un `.pcert`, puis le rejouer avec `Verify.lean`. La preuve
locale des primitives ne couvre pas les gardes et reprises de
l'appelant, ni `Temoin.pdl`.

## Comparaisons expérimentales

Les modes `diff` et `mutations` du candidat partagent les
contrôles et la restitution des comparaisons existantes et utilisent
les règles du banc à la place du noyau Lean. Le producteur et la
recherche restent inchangés. Le budget pilote est partagé par les deux
côtés et les preuves de comparaison.

Quatre cas dans chacun des deux modes — domaine réduit, modification
équivalente, corps fautif et garantie affaiblie — ont donné les mêmes
faits et codes que le CLI officiel sur Ubuntu/WSL 2 hors réseau. Ce
corpus ne couvre pas tous les échecs et budgets, et le CLI officiel ne
prend aucune décision au moyen du pilote.

Le pilote contrôle la version et la révision Lean avant exécution.
Les refus de fermeture et de témoin donnent le nom de la fonction et
de l'obligation ; les obligations de comparaison sans fonction
dans la signature du contrôleur sont identifiées `comparison`.

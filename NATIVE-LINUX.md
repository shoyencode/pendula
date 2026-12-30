# 3A — Interfaces internes du pilote natif Linux

Ce contrat décrit l'abaissement et son harnais V6,
la [construction 3C](BUILD-PILOT-LINUX.md) et
le [complément de sorties et de sites de 3D](NATIVE-LINUX-3D.md).
La voie retenue pour la v0.1 est **K/2 → C restreint
→ ELF64 Linux x86-64** (conventions SysV via la chaîne C). Les observations
figées portent uniquement sur Ubuntu x86-64 sous WSL 2 ; WSL 2 n'est pas
un prérequis du futur produit. Le pilote reste hors CLI et hors des
[paquets locaux](DISTRIBUTION.md). Ce contrat interne ne publie ni ABI,
ni format, ni runtime.

## Admission et fermeture

Dans [PilotMaximum.lean](tools/PilotMaximum.lean), `load` lit un seul
`.pdl` UTF-8 et appelle `build` sur ce module. Le
[frontal](Pendula/Compiler.lean) type toute l'unité, sans résolution de
fichiers importés sur disque ; `build` évalue ses constantes. `lower`
choisit ensuite une racine non constante par son nom qualifié. Entrée
absente ou constante : `ENTRY`. Un enregistrement ou une table déclarés
dans l'unité suffisent à faire refuser l'émission, même sans référence
depuis la racine.

| Racine (`Entry`) | Signature exigée | Fermeture d'abaissement |
|---|---|---|
| `Demo::maximum` (par défaut) | Deux `I32` → `I32`, exactement deux `ensures`, aucun `requires` | Racine seule. `upper` et `member` sont les noms du [témoin](examples/Demo.pdl), pas des noms imposés par le filtre. |
| `Precise::successor` | Un `I32` → `Result<I32, motif unique>` | Racine seule. Le filtre exige un motif unique, pas son orthographe `Limit`, qui vient du [témoin](examples-precise/Precise.pdl). |
| `Precise::incrementOrKeep` | Un `I32` → `I32` | Racine et, si utilisé, `Precise::successor`, non constant, déclaré avant elle et de la signature ci-dessus. L'appel n'est admis que dans le corps de la racine ; aucun appel dans l'appelé ni dans une clause. |

`emitExpr` accepte, pour les trois racines, les références locales (dont
`result` en postcondition), les littéraux `I32` dans la plage et `Bool`,
`if`, `>=` signé, `=`, `and` et `or` stricts. Le mode précis ajoute `<`
signé, `+` vérifiée, `implies`, `ok`, `error`, `case` sur un résultat à
motif unique et l'égalité de tels résultats (tag, puis charge seulement
pour `ok`). Le `case` ne lie la charge que dans la branche `ok`. Il n'y a
ni paramètre `Bool` à la frontière C, ni référence à une constante globale
dans la fermeture, ni `as_int`, soustraction, liaison `bind` hors `case`, appel
général, récursion ou `Result` imbriqué. Un terme que K/2 accepte peut
donc être hors pilote.

Le parcours d'émission inspecte corps et clauses des fonctions de la
fermeture, même les sous-arbres non exécutés. Une fonction non appelée
n'est pas abaissée. `emitFile` n'écrit le C sur stdout qu'après succès
complet ; sur refus traité, statut 1, stdout vide et diagnostic JSON
sur stderr (`PILOT_UNSUPPORTED` pour le filtre, avec site et propriétaire,
clause et détail si fournis). Le harnais n'entame alors ni compilation ni
liaison. Voir `dead-branch`, `clause-rhs` et `dead-callee-clause` dans
[le corpus](tools/test-pilot-maximum.py).

## Frontière `Lowered` et convention d'appel C

`lower : Entry → UnitK → Except Issue Lowered` remet `name`, `arity`,
`resultReason` (motif du retour de la racine, ou absent) et `definitions`
(texte C : `fail`, types du mode précis, éventuel `callee`, puis `run`).
`assembleLinux` concatène `linuxPreamble`, ces définitions et `linuxDriver`
dans **une seule unité C** ; il ne retype pas K/2 et ne lance pas la
chaîne. Le préambule exige les macros `__linux__` et `__x86_64__` ;
`runTool` teste Linux, tandis que le harnais exige spécifiquement Ubuntu
x86-64/WSL 2. C'est `main` qui décode les arguments, alloue les sorties et
sérialise l'observation.

| Symbole C | Paramètres dans l'ordre effectif |
|---|---|
| `static int run` (`maximum`) | `int32_t arg0, int32_t arg1, int32_t *value, const char **issue, uint32_t *fuel` |
| `static int run` (`successor`) | `int32_t arg0, struct result *value, const char **issue, uint32_t *fuel` |
| `static int run` (`incrementOrKeep`) | `int32_t arg0, int32_t *value, const char **issue, uint32_t *fuel` |
| `static int callee` (si émis) | Comme `run` pour `successor`, puis `const char *const *pre_issues` seulement si l'appelé a des préconditions. |

Les scalaires passent par valeur ; les agrégats ne traversent pas
l'appel par valeur. `struct result` contient un `enum result_tag` (`result_ok`
ou `result_error_0`) et un `int32_t payload`. Le seul tag d'erreur
représente le motif déclaré, pas une table de motifs ; sa charge n'est
pas significative. Le C utilise `bool` pour les temporaires booléens.
Aucune taille ou disposition binaire d'agrégat n'est promise à un
consommateur externe.

Les pointeurs désignent des emplacements valides fournis par l'appelant :
sortie du bon type, emplacement inscriptible pour le pointeur de
diagnostic, compteur partagé inscriptible, tous vivants pendant l'appel.
`run` reçoit ces adresses de `main` ; `callee` reçoit un temporaire de
l'appelant et les mêmes pointeurs `issue` et `fuel`. Le tableau composé
`pre_issues` est fourni à chaque site, dans l'ordre des préconditions ;
seul l'appel en cours s'en sert. `fail` écrit dans `*issue` l'adresse
d'un littéral C (durée statique) et retourne 1 ; l'échec de `callee`
remonte tel quel en statut 1, avec le même diagnostic. Le statut 0 rend
`*value` utilisable, seulement après les postconditions ; il ne rend
pas `*issue` utilisable. Au statut 1, aucune valeur de retour n'est
exploitable. `error(Limit)` est une valeur normale de statut 0.

## Ordre et budget

`emitFunction` suit `invoke` et `checkClauses` dans
[Eval.lean](Pendula/Eval.lean) pour ce fragment : préconditions dans leur
ordre relatif, corps, puis postconditions dans leur ordre relatif, y
compris sur un résultat métier en erreur. Arrêt à la première faute.
Les opérandes et l'argument de l'appel sont calculés avant usage ; un
binaire visite la gauche puis la droite, sauf `implies` qui saute la
droite si la gauche est fausse. `and` et `or` évaluent les deux côtés
sauf faute antérieure. `if` et `case` ne calculent que la branche retenue.
`+` calcule deux I32 en `int64_t`, vérifie les bornes, puis réduit à
`int32_t`, même dans une clause.

`evaluate`/`visit` et `emitExpr` débitent une unité avant chaque nœud
effectivement visité, références, littéraux et nœud d'appel compris.
`UnitK.run` et `linuxDriver` partent d'un budget de 100 000 partagé entre
racine, clauses et appels ; le décodage des arguments n'y est pas débité.
`build` a son budget séparé de 100 000 par constante. Le nœud qui aurait
besoin de la 100 001e visite donne `EVAL_LIMIT` à son propre site, pas
un délai de processus ni un `OVERFLOW`. Les cas `budget-100000` et
`budget-100001` distinguent le retour de `2147483647` et l'arrêt au site
`budget-over.pdl:16:21` sans clause.

## Lanceur : arguments, statut et observation

`read_i32` exige un `-` facultatif suivi d'au moins un chiffre ASCII
(`0`–`9`), sans espace, `+`, séparateur ni préfixe ; `strtoimax` en base
10 et le contrôle de plage excluent toute valeur hors I32. La mauvaise
arité est traitée avant les valeurs d'argument. Ce décodage est plus
strict que `readArg`/`String.toInt?` de K/2 (la contre-revue cite `1_0`).
`oracle` utilise `UnitK.run`, **pas** `lower`, et écrit sur stdout aussi
bien l'issue normale (statut 0) que le diagnostic traité (statut 1).
L'accord ne porte que sur les cas et graphies comparés.

`linuxDriver` émet un objet JSON UTF-8 suivi de LF sur stdout, sans
champ de version ; stderr reste vide en fonctionnement normal. V6
(`elf_record` et `elf_outcome` dans [le harnais](tools/test-pilot-maximum.py))
vérifie la forme et le statut, mais pas la justesse de l'observation :

| Statut | Classe V6 | Champs exacts et sens |
|---|---|---|
| 0 | `result` | `{"value":3}` pour les racines scalaires ; `{"kind":"ok","value":1}` pour `successor`, avec un entier signé I32, jamais un booléen ni un flottant. |
| 0 | `business-error` | `{"kind":"error","reason":"Limit"}` sur le témoin `successor`, sans `value`. V6 valide une chaîne non vide, pas le motif déclaré ; `compare` impose l'attendu littéral. |
| 1 | `k2-diagnostic` | `ARGUMENT` : `tag` seul. `ARITY` : `tag`, `owner` égal à la racine. `EVAL_LIMIT`, et `OVERFLOW` hors `maximum` : `tag` et site. `POSTCONDITION`, et `PRECONDITION` hors `maximum` : `tag`, site, `owner`, `clause`. V6 admet la racine comme propriétaire et aussi `Precise::successor` pour `incrementOrKeep`. Aucun de ces diagnostics ne porte de valeur. |
| 2 | `incompatible-status` | Le lanceur ignore `SIGPIPE` dans son propre processus. S'il ne peut pas établir cette disposition, il tente d'écrire `pilot: SIGPIPE` sur stderr. Si `puts`, `printf` ou `fflush(stdout)` échoue (y compris sur un tube sans lecteur), il tente d'écrire `pilot: stdout`. Dans les deux cas, aucun octet émis ne vaut résultat K/2. |

`observation` utilise le site du `Token` K quand il existe : `file`
(chemin transmis à `load`), `line`, `column` (à partir de 1). Le
[lexeur](Pendula/Parser.lean) ramène CRLF à LF avant de compter par
caractère. Une clause
fausse donne son étiquette et le propriétaire ; le site est l'étiquette,
sauf pour une précondition de l'appelé, où il est le site d'appel
(`positive`, `pre-order.pdl:17:8`). `upper`, `member`, `next`, `atLimit`
et `nonNegative` illustrent les positions d'étiquettes. `OVERFLOW` et
`EVAL_LIMIT` conservent le site du nœud sans inventer propriétaire ou
clause, même dans une clause. `ARITY` et `ARGUMENT` n'ont pas de site.
Le champ `observedResult` de l'`Issue` K/2 de postcondition n'est pas
sérialisé. Il n'y a ni carte source indépendante ni position
déduite de l'ELF ; V6 vérifie seulement que le site est complet, avec
fichier non vide et coordonnées entières positives.

## V6 : identité, collecte et comparaison

`build` sépare l'émission (`lake --no-cache env lean -DwarningAsError=true`),
la compilation en objet (`gcc -std=c11 -O0 -g -Wall -Wextra -Werror -pedantic`)
et la liaison GCC avec `ld.bfd`. `readelf` conserve les inspections et le
harnais vérifie ELF64 x86-64, objet `REL`, exécutable `DYN` ou `EXEC` et
interpréteur `/lib64/ld-linux-x86-64.so.2`. `pin_image` mémorise le
chemin absolu et le SHA-256 local dans `images.jsonl` (`private-campaign`).
`observe_elf` ouvre deux fichiers de collecte distincts, puis contrôle
que l'image est un fichier ordinaire selon `lstat` et relit son
empreinte. `image-unreadable` (notamment fichier absent ou lien
symbolique) et `image-mismatch` interdisent le lancement. Ce contrôle
du fichier n'est pas atomique avec `Popen`, n'authentifie pas une
référence et n'atteste ni l'image chargée ni ses dépendances.

Le lancement est direct, sans shell, avec `LC_ALL=C`. Une erreur
`Popen` donne `launch-failed` et l'`errno` disponible, sans conclure à une
cause du chargeur. Le délai (120 s pour le vrai pilote) porte sur
l'attente de l'enfant direct ; à expiration il est tué puis récolté
(`timeout`, statut après arrêt journalisé séparément). Un retour négatif
donne `signal`. Le harnais n'impose ni quota de sortie ni gestion de
l'arbre des processus. Après une fin normale, il rejette d'abord tout
statut hors 0/1, puis examine stdout, vérifie la forme et son accord
avec le statut, et exige enfin stderr vide.

`elf_record` distingue `missing-output`, `truncated-output` (pas de
LF), `extra-output` (octets après le premier LF ou contenu non blanc
après l'objet), `malformed-output` (UTF-8 ou JSON invalide, doublons,
constantes JSON non standard) et `invalid-record` (objet ou forme
attendue absents). Le LF doit être le seul et dernier ; le lecteur
tolère espace, tabulation et CR autour de l'objet sur cette ligne,
contrairement à la forme compacte émise. `unexpected-stderr`, un
`incompatible-status` ou une erreur d'E/S de collecte
(`collection-failed`) ne livrent pas d'observation. Le corpus 3D simule
un échec de lecture des attributs de stderr après un retour 0, même si
stdout contient un objet complet. Les flux sont conservés en octets, séparément du
décodage, dans la mesure où la collecte le permet.

`commands.jsonl` relie entrée, commande, dossier, provenance,
empreintes attendue et observée, lancement, délai, statut (ou absence),
classe, signal ou `errno` selon le cas, et noms des fichiers de flux
relatifs au dossier de campagne. La présence
d'octets sur stdout, même un objet plausible, ne vaut pas résultat.
`compare` compare séparément le statut et l'objet de l'oracle puis
ceux de l'ELF aux attendus littéraux du harnais, consignés dans
`expectations.jsonl` mais non relus pour la comparaison ; il
contrôle ainsi les faits du cas, pas le texte traduit. `refuse` compare
le diagnostic d'émission à un attendu distinct. Le
[corpus V6](tools/test-pilot-observation.py) contrôle la collecte et son
journal avec un petit ELF de test, des données inertes et un refus
`EACCES` simulé, indépendamment du différentiel K/2.

## Matrice de passage à instruire, pas de décision 3C/3D

La remise et la contre-revue du candidat du 24 décembre 2026
rapportent dix sources C identiques à chemins logiques identiques, 31
attendus (28 accords K/2–ELF, dont 15 valeurs, 1 erreur métier et 12
diagnostics ; 3 refus d'émission), 29 essais V6 et sept régressions K/2
distinctes. Hôte observé : Ubuntu 26.04.1 LTS x86-64/WSL 2 ; chaîne
préexistante Lean 4.37.1, GCC 15.2, binutils 2.46, glibc 2.43 et Python
3.14.4. Ce sont des résultats du dossier figé, pas des essais de cette
remise documentaire. Les identifiants V1–V6 ci-dessous reprennent le
volet Linux du cadrage historique, sans adopter ses propositions
comme décisions.

| Axe | Observé dans le socle | À soumettre aux lots 3C et 3D | Hors périmètre de ce lot |
|---|---|---|---|
| **V1 — Valeurs, chaîne et mise en paquet (3C)** | `v1-1` à `v1-7` : signes, égalité, bornes, valeur supérieure à 255 ; phases et inspections ELF séparées. | Identifier chaîne, provenance et dépendances par phase ; définir le contenu et la réception du paquet Linux séparément des paquets source actuels. Décider si et comment exercer pile, registres et arguments au-delà des registres, en comptant les pointeurs. | ABI publique, qualification de redistribution, reproductibilité ELF octet pour octet. |
| **V2 — Appel et issues (3C/3D)** | `successor-*` et `keep-*` : `ok`, `error(Limit)`, reprise scalaire et appel acyclique. | Fixer les signatures privées retenues, les tags et la charge ; comparer la restitution par le processus aux attendus indépendants et à K/2. | Appels généraux, `Result` imbriqués, stock ou témoin 2E comme cas natifs. |
| **V3 — Clauses, entrées et localisation (3D)** | `v3-upper`, `v3-member`, arité/plage, `caller-pre-first`, `callee-pre-site`, `callee-post-*` ; sites de tokens, pas de carte. | Relier aux positions d'origine en LF et CRLF ; décider chemin logique, identité d'une éventuelle carte et traitement d'un site absent ou périmé. Figer les graphies communes comparables. | Localisation inventée, débogueur complet ou obligation de DWARF complet. |
| **V4 — Ordre et arithmétique (3C/3D)** | `callee-overflow` et témoins précis : addition vérifiée, garde à la borne, ordre des clauses ; règles des opérandes lues dans le code. | Choisir les cas obligatoires distinguant ordre, première faute et court-circuit, y compris dans les clauses, pour les opérations effectivement retenues. | Présenter la soustraction ou tout autre opérateur non admis comme déjà exercé. |
| **V5 — Filtre, budget et rejeu Linux (3C/3D)** | Trois refus localisés, seuils 100 000/100 001, différentiel sur un seul environnement Ubuntu/WSL 2. | Figer le jeu positif/négatif et la méthode de rejeu sur candidature Linux identifiée ; conserver attendus, statuts, premiers écarts et voies non effectuées. Calibrer répétitions et plafonds d'environnement sans changer le budget K/2. | Qualification de tous les Linux, autre cible active, décision J3. |
| **V6 — Runtime, transport et identité (3D)** | 4 observations admises, 20 rejets de sortie/format/statut, 1 signal, 1 délai et 3 non-lancements ; empreinte du fichier avant lancement. | Figer démarrage, protocole (dont éventuel versionnage), statuts et politique de canal fermé ; décider les cas et la collecte à exiger pour dépendance absente, interruption, écritures courtes ou en échec, et limites de ressources. | Attestation du chargeur, runtime complet, identification d'une cause OS par le texte de stderr. |

Une concordance du corpus n'est ni une équivalence du fragment ni une
preuve machine ; l'identité des dix C n'est pas la reproductibilité du
binaire. Les [preuves K/2](PROOF.md) concernent leur modèle, non le C
ou l'ELF, et restent distinctes du contrôle des références avec OpenSSH :
une référence signée n'est pas une preuve. Le [sujet K/1](PROFILE.md)
fixé à la main ne désigne pas cette unité typée K/2. Un refus du pilote
n'est pas une réfutation ; un contrôle absent, interrompu ou périmé
est indéterminé. Arrêt pour contre-revue documentaire, sans ouverture
de 3C, 3D ou J3.

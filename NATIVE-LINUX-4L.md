# 4L — Frontière du maximum dans l'ELF lié

**Résultat pour contre-revue.** Dans l'ELF J3 de `Demo::maximum`, la
fonction locale `run` compare les deux I32 en ordre signé, sélectionne
une entrée et ne l'écrit en sortie qu'après `upper` puis `member`.
C'est une lecture des octets et du C conservé, pas un transfert de la
[preuve 4T](NATIVE-LINUX-4T.md). Le premier raccord sémantique de 4T,
de l'évaluateur K/2 au bloc source du modèle, reste non établi.

## Pièces et provenance

Étude interne du 24 décembre 2026, après l'intégration de 4T.
Inspection sous **Ubuntu 26.04.1 LTS x86-64 / WSL 2**, noyau
`6.18.58.1-microsoft-standard-WSL2`, `readelf` et `objdump` GNU 2.46.
La campagne J3 déclare le même environnement selon ses journaux Git.
La note est le seul fichier ajouté,
avec assistance GitHub Copilot ; aucun changement de code, de dépendance,
de licence ni de base de confiance.

`J3` désigne le dossier de campagne non inclus dans la copie de transfert.
Les chemins courts sont relatifs à `J3/evidence/build-pilot-linux/maximum`.

| Pièce | SHA-256 recalculé |
|---|---|
| `pilot.elf` (21 496 octets) | `b52dfeceee0635deb769557aaf5fd0730758d4e9700b61faa39a2018f041f529` |
| `pilot.c` | `afdfb61b1bd30d29c620b72cc100582ae0e5230182437134997e7abacd3b8c64` |
| `pilot.o` | `61b8abb4311803ecc1f1426a50db05f7c157ce8265b0d9bc8270a5e0665c778f` |
| `build.json` | `03910dbcd33b31e1978b847c1262cad20318b5aed01475cf00b00cac9d12ba18` |
| `commands.jsonl` | `ec7483c4789af532488892eb6d8993dfa9e8ef5b73d064c31e64e2bec4242f2b` |
| `J3/evidence/campaign.json` | `0b4dc083787d28756f674c1fc746efdddbf4a9ea99a5c98472ed1ba2218bae14` |
| `J3/checkout/examples/Demo.pdl` | `ad901c14334076dde07977914e8e8fa9cff4a28ac121543dd73ec36db394398f` |
| `J3/SHA256SUMS` | `e6b59b7e62725965673696727990b9cc881b86c8097de7adef9a3d6af90aef84` |

`build.json`, `git-revision.stdout` et `campaign.json` concordent sur
la révision J3. Le fichier source conservé correspond aux mêmes octets
dans J3 et dans 4T intégré.
Le journal de construction local enregistre trois statuts 0 : émission
via `tools/PilotMaximum.lean` (Lean 4.37.1, entrée par défaut
`Demo::maximum`), compilation C11 avec GCC 15.2.0 (`-O0 -g`), puis
liaison GCC avec `ld.bfd` 2.46. `pilot-emit.stdout` et `pilot.c` sont
identiques octet pour octet. La contre-revue a revérifié 43 entrées
de `SHA256SUMS` : les 35 fichiers de `maximum/`, les trois journaux
`commands.jsonl`, `expectations.jsonl` et `images.jsonl` du dossier
parent, les quatre flux `signed-*.stdout`/`signed-*.stderr` et
`evidence/campaign.json`. Ce n'est pas l'intégralité de la campagne.

Dans le dossier parent du maximum, `images.jsonl` épingle cette image ;
le journal `commands.jsonl` enregistre pour `signed-elf` cette même
empreinte attendue et relue avant lancement. Pour `(-1, 256)`,
`signed-k2` et `signed-elf` rapportent chacun 0, stdout
`{"value":256}` suivi de LF, stderr vide, en accord avec
`expectations.jsonl`. C'est une observation historique J3 sur Ubuntu/WSL 2,
pas un essai 4L ni une mesure de l'image chargée. Les empreintes et
journaux locaux ne remplacent ni une référence externe ni une décision
du commanditaire.

## Identifier les octets liés et l'appel privé

`readelf` identifie un ELF64 x86-64 little-endian `ET_DYN` avec le
drapeau `PIE` et l'interpréteur déclaré `/lib64/ld-linux-x86-64.so.2`.
Dans `.symtab`, `run` est `FUNC LOCAL`, section 14 (`.text`), valeur
`0x124b`, taille `0x537` (1 335 octets). Le nom `run` est commun aux
racines du pilote ; l'attribution à `Demo::maximum` repose sur
`build.json`, l'émission conservée et les littéraux. La section a l'adresse de
liaison et le début fichier `0x1140` ; le segment `PT_LOAD` `R E`
commence à `0x1000` dans les deux espaces. Le calcul du décalage donne
donc la plage fichier **`[0x124b, 0x1782)`**. Son SHA-256 est
`1b0bfd0ceb0722bd642fcb9b0d7bca2d6df0df82ce929f08e42c0364f38e3b8f`.
L'égalité numérique des décalages et adresses de liaison n'identifie
pas une adresse chargée : pour ce PIE, il faudrait y ajouter le biais
de chargement effectif, non observé ici.

L'objet `REL` conservé place `run` à `0x22` dans sa `.text` (section 1,
début fichier `0x40`), de même taille. Sur la plage de `run`, les 22
entrées de `.rela.text` sont des `R_X86_64_PC32` vers `.rodata`.
Avec la contribution de `.rodata` de l'objet à `0x2008` dans l'ELF
(section liée à `0x2000`), le calcul `S + A - P`, où `P` est l'adresse
liée du champ de quatre octets, restitue exactement ces champs. Les
1 335 octets de l'objet, après remplacement de ces seuls champs en
mémoire, coïncident avec la tranche de l'ELF ; les 22 chaînes JSON
ciblées coïncident aussi dans l'objet, l'image et le C. Aucun
déplacement de `run` n'est laissé à une relocalisation dynamique dans
le fichier inspecté. Les appels directs relatifs de `run` visent tous
le symbole local `fail` à `0x1229` ; ils ne passent pas par la PLT.
Ce rapprochement est binaire et local, pas une preuve de l'éditeur de liens.

Le [contrat interne](NATIVE-LINUX.md#frontière-lowered-et-convention-dappel-c)
et le C (`pilot.c:15`, appel à la ligne 118) donnent la signature ; les
sauvegardes aux adresses `0x1257` à `0x1265` confirment l'ordre et les
largeurs de l'appel **SysV AMD64** dans `run` :

| Paramètre | Registre à l'entrée | Emplacement dans `run` |
|---|---|---|
| `int32_t arg0` (`a`) | `edi` | `[rbp-0x44]`, 32 bits |
| `int32_t arg1` (`b`) | `esi` | `[rbp-0x48]`, 32 bits |
| `int32_t *value` | `rdx` | `[rbp-0x50]`, pointeur 64 bits |
| `const char **issue` | `rcx` | `[rbp-0x58]`, pointeur 64 bits |
| `uint32_t *fuel` | `r8` | `[rbp-0x60]`, pointeur 64 bits |

Aucun de ces arguments n'est passé sur la pile. L'appelant C fournit
trois emplacements distincts, valides et inscriptibles, et initialise
`fuel` à 100 000 (`pilot.c:108–118`). Le statut `int` revient dans
`eax`, pas la valeur I32. Sur les chemins de refus, `run` passe
`issue` en `rdi` et l'adresse du littéral en `rsi` à `fail`, puis
rejoint l'épilogue sans réécrire `eax` ni passer par le stockage de
`*value`. Le C de `fail` (lignes 10–13) écrit `*issue` et retourne 1.
Sur succès, l'appelant C lit `value`, pas `issue` ; le transport du
processus n'est pas analysé au niveau des instructions.

## Chemin de calcul dans `run`

Les adresses suivantes sont des adresses **de liaison**. Après les
quatre visites communes, `0x1348` (`3b 45 d4`) compare `a` dans `eax`
à `b` dans `[rbp-0x2c]`, sur 32 bits. `0x134b` (`0f 9d c0`,
`setge al`) matérialise la condition signée `SF = OF`, égalité incluse ;
`je` à `0x1355` saute si ce booléen vaut zéro, après le `cmp` à `0x1351`,
pas d'après les drapeaux du `cmp` signé. La branche vraie reste
à `0x1357`, charge `arg0` à `0x138b` et stocke sa valeur à `0x1394` ;
la fausse saute à `0x1399`, charge `arg1` à `0x13cd` et stocke sa valeur
à `0x13d6`. Les deux écritures visent le même candidat
`[rbp-0x34]` (`t3`), avant la jonction à `0x13d9`. C'est la garde
du C conservé (`pilot.c:24–40`), pas le bloc transformé de 4T.

- **MAX-1 / `upper`** (`pilot.c:41–62`) : les `cmp`/`setge` à
  `0x14b8`/`0x14bb` et `0x156c`/`0x156f` comparent le candidat
  respectivement à `a` puis `b`. `and` à `0x157d` combine les deux
  résultats ; les deux opérandes sont calculés, hors faute antérieure.
  Le saut à `0x158f` n'entre dans `member` (`0x15ac`) que si `upper`
  est vraie. Sinon, le chemin appelle `fail` à `0x15a2` avec le
  littéral à `0x23b0` : `POSTCONDITION`, `Demo::maximum::upper`,
  `examples/Demo.pdl:4:11`.
- **MAX-2 / `member`** (`pilot.c:63–84`) : les `cmp`/`sete` à
  `0x168b`/`0x168e` et `0x173c`/`0x173f` testent l'égalité 32 bits
  du candidat avec `a` puis `b`. `or` à `0x1749` est strict de même.
  Le saut à `0x1758` n'atteint la restitution (`0x1772`) que si
  `member` est vraie. Sinon, appel à `0x176b`, littéral à `0x2620` :
  `POSTCONDITION`, `Demo::maximum::member`, `examples/Demo.pdl:5:11`.
- **Restitution** (`pilot.c:85–86`) : chargement du pointeur `value`
  à `0x1772` et du candidat à `0x1776` ; `0x1779` (`89 10`) écrit
  32 bits à l'adresse pointée. `0x177b` met `eax` à zéro ; l'épilogue
  commun est `leave` à `0x1780`, `ret` à `0x1781`.

Chaque test de budget charge le compteur de 32 bits et le teste ; sur
non-zéro le chemin le décrémente d'une unité, sinon il appelle `fail`
avec `EVAL_LIMIT` et quitte `run`. L'ordre des sites a été contrôlé
contre les littéraux C et liés. Tous les sites ci-dessous sont dans
`examples/Demo.pdl` ; le diagnostic de budget ne contient ni `owner`
ni `clause`, même lorsqu'il survient dans une clause.

| Partie | Adresses des `test`, dans l'ordre | Sites ligne:colonnes, dans le même ordre |
|---|---|---|
| Corps, préfixe commun | `126f`, `12a3`, `12d7`, `1311` | 7 : `3, 8, 6, 11` |
| Corps, vrai (`a >= b`) | `135d` | 7 : `18` |
| Corps, faux (`a < b`) | `139f` | 7 : `25` |
| `upper` | `13df`, `1413`, `1447`, `1481`, `14c7`, `14fb`, `1535` | 4 : `30, 25, 18, 28, 41, 34, 44` |
| `member` | `15b2`, `15e6`, `161a`, `1654`, `169a`, `16ce`, `1708` | 5 : `30, 26, 19, 28, 40, 33, 42` |

Il y a donc 20 sites de budget dans les octets, mais **19 débits** sur
un chemin complet : `4 + 1 + 7 + 7`. Avec les 100 000 crédits du
lanceur, ce tracé laisserait 99 981 crédits à la restitution. C'est
un comptage statique, pas une mesure de durée ni un exercice des
refus ; aucune précondition n'est émise pour ce témoin.

## Jusqu'où va le raccord

| Statut | Niveau | Ce que 4L retient |
|---|---|---|
| **Démontré** | Modèle Lean 4T | Sur toutes les paires I32, la garde signée inversée **avec permutation des branches** conserve le retour normal, la valeur, `upper` et `member`. La preuve dépend de `propext` ; ce n'est un certificat ni [K/1](PROFILE.md) ni [K/2](PROOF.md). |
| **Observé** | Témoin K/2 et modèle 4T | 4T reconnaît structurellement le corps et les clauses du témoin typé. Ses comparaisons de valeurs sont des essais, pas une simulation universelle. |
| **Observé** | K/2, C, objet et ELF J3 | Le [générateur](tools/PilotMaximum.lean) et l'[évaluateur](Pendula/Eval.lean) suivent un ordre de visites correspondant à la lecture du C et de `run`. Provenance déclarée, raccord des octets et accord J3 sur le cas signé ci-dessus ; aucune équivalence sémantique de compilation. |
| **Supposé** | Interprétation statique et appel | Décodage des outils, sens des instructions x86-64, convention SysV et préconditions mémoire de l'appel C (pointeurs distincts, valides, inscriptibles pendant l'appel). |
| **Inconnu** | Transfert sémantique et exécution | Pas de théorème `UnitK.run` vers le modèle ni vers le C émis, ni de preuve C vers les instructions liées. Adresse effective, octets et dépendances chargés non contrôlés ; autre hôte, autre construction et canaux du processus non qualifiés. |

**Premier maillon manquant.** Sur le témoin typé reconnu, il faudrait
établir, pour toute paire I32 admise, que `UnitK.run` et le bloc source
de 4T donnent le même retour normal et les mêmes évaluations de
clauses. `evaluate` et `invoke` sont `partial` ; leurs équations ne sont
pas déroulées par cette preuve. La seule voie J3 a une autre première
obligation non établie : relier sémantiquement `UnitK.run` et le C
conservé pour les mêmes valeurs typées, avec l'ordre des visites, le
budget et la première issue observable. La ressemblance des contrôles
ne décharge ni cette obligation ni celle du passage du C à l'ELF.
La variante transformée n'a été ni abaissée ni liée dans l'image J3.
Le sujet K/1 fixé à la main et le contrôle de références par OpenSSH
restent distincts.

Pour la contre-revue statique, depuis le répertoire privé du maximum :

```bash
set -euo pipefail
export LC_ALL=C
sha256sum pilot.c pilot.o pilot.elf
cmp pilot.c pilot-emit.stdout
readelf -hW -lW -SW -sW -rW pilot.elf
readelf -SW -sW -rW pilot.o
dd if=pilot.elf iflag=skip_bytes,count_bytes skip=$((0x124b)) \
  count=$((0x1782-0x124b)) status=none | sha256sum
objdump -d -Mintel --disassemble=run pilot.elf
```

Ces commandes restituent les données de l'inspection, pas le
rapprochement à elles seules. Pour reproduire la comparaison,
reprendre les 22 entrées PC32 dont le décalage objet est dans
`[0x22, 0x559)` : `S` vaut `0x2008` et `P` vaut `0x1229` plus le
décalage de l'entrée. Comparer les quatre octets little-endian de
chaque `S + A - P`, puis la tranche complète ainsi ajustée et les
littéraux désignés. Les 20 sites se comptent dans le désassemblage ;
le compte de 19 suit un seul des deux chemins du corps.

Lecture seule sous Linux : aucune exécution ou reconstruction de
l'image, aucun rejeu de certificat, aucun changement de verdict.
Arrêt pour contre-revue 4L ; ni J4, ni réception, ni publication.

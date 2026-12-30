# Pendula

Pendula vise à devenir un **langage généraliste à vérification formelle intégrée**,
pour les développeurs et les agents IA supervisés. Le sous-ensemble actuel
couvre les fonctions pures ; l'état, les effets et les applications natives
relèvent des lots suivants. Ses contrats font partie du langage.
**Pendula K** est sa représentation typée ; **Pendula Proof** désigne l'assistant
et ses outils. Lean est le noyau candidat de cette expérience, pas la syntaxe
que devront écrire les utilisateurs de Pendula.

**Lot 2A expérimental — enregistrements immuables.** Le frontal compile les sources `.pdl` en une unité
typée K/2. L'assistant génère des certificats pour les contrats de cette
unité ; le contrôleur peut les rejouer sans le moteur de recherche.
Le démonstrateur K/1 du maximum reste indépendant. Il n'y a ni binaire
applicatif ni verdict de publication.

**Démarrage rapide.** Voir [installation hors ligne et réception](DISTRIBUTION.md)
pour les deux paquets, les prérequis et le lecteur indépendant. Dans une
installation complète, avec Lean 4.37.1 et Lake sur le `PATH` :

| Opération | PowerShell sous Windows x64 | Bash sous Ubuntu x64 |
|---|---|---|
| Diagnostic | `.\pendula.ps1 doctor` | `bash pendula.sh doctor` |
| Maximum | `.\pendula.ps1 run Demo::maximum examples\Demo.pdl '--' 2 3` | `bash pendula.sh run Demo::maximum examples/Demo.pdl -- 2 3` |
| Rejeu avec [sélection explicite](DIAGNOSTICS.md#sélection-explicite-sans-arguments) | `.\pendula.ps1 verify --format json` | `bash pendula.sh verify --format json` |

Les lanceurs résolvent les chemins depuis leur propre répertoire. Avec des
sources non installées, lancer d'abord `.\pendula.ps1 setup` ou
`bash pendula.sh setup`. Les commandes détaillées ci-dessous restent utilisables.

Le [guide d'intégrité](INTEGRITY.md) décrit la capture de sources, la
reconstruction sans cache et la vérification locale d'une référence signée
avec OpenSSH. **Approuver les clauses ne prouve pas que le corps les respecte.**

Le [guide de preuve](PROOF.md) explique comment utiliser `prove` et `verify`.
Comparer [la clause monotone seule](examples/Demo.pdl) avec
[la variante précise](examples-precise/Precise.pdl) : la première permet
plusieurs résultats pour la même entrée, même si son implémentation la respecte.

Les [diagnostics](DIAGNOSTICS.md) sont produits localement, sans LLM. Le
mode développeur explique le problème et propose une piste. `--verbose`
expose les obligations ; `--format json` produit le [rapport versionné](diagnostics.schema.json).
Ces options sont combinables. Les commandes `diff` et `mutations` comparent
les promesses sans changer les sources ni approuver une version.

## Essayer le compilateur

Extrait de [Demo.pdl](examples/Demo.pdl) :

```text
module Demo;

fn maximum(a: I32, b: I32) -> I32
  ensures upper: result >= a and result >= b;
  ensures member: result = a or result = b;
{
  if a >= b then a else b
}
```

### Windows x64

Depuis `Pendula`, dans PowerShell, avec la chaîne isolée déjà installée :

```powershell
$env:Path = (Resolve-Path '..\.pendula-tools\lean-4.37.1-windows\bin').Path + ';' + $env:Path
lake --rehash build Pendula
if ($LASTEXITCODE -ne 0) { throw 'Construction du frontal impossible' }
lake env lean --run Main.lean compile examples\Demo.pdl
lake env lean --run Main.lean run Demo::maximum examples\Demo.pdl -- 2 3
lake env lean --run Main.lean run Stock::reserve examples\Stock.pdl examples\Policy.pdl -- 10 11
```

Les deux appels renvoient `3` puis `error(Insufficient)`. Le lanceur Lean ne
demande pas WSL. Sur le poste de développement, la construction de
`pendula.exe` a abouti mais Microsoft Defender a bloqué son exécution directe
(événement 1121). Le lanceur Lean est la voie retenue pour Windows. Le lot 1G
ne requiert ni `pendula.exe`, ni élévation de privilèges, ni exception de sécurité.

### Ubuntu x64 sous WSL 2

Utiliser une copie des sources sans `.lake` sur le système de fichiers Linux :
les objets Windows et Linux ne sont pas interchangeables. Depuis le dossier
`Pendula` ouvert dans Ubuntu :

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
work=$(mktemp -d -p "$HOME" pendula.XXXXXXXX)
cp -r Pendula examples examples-precise examples-records Main.lean Verify.lean TestCompiler.lean TestIntegrity.lean TestProof.lean TestDiagnostics.lean TestRecords.lean diagnostics.schema.json lakefile.toml lake-manifest.json lean-toolchain "$work" &&
cd "$work" && lake build
.lake/build/bin/pendula compile examples/Demo.pdl
.lake/build/bin/pendula run Demo::maximum examples/Demo.pdl -- -1 2
.lake/build/bin/pendula run Stock::reserve examples/Stock.pdl examples/Policy.pdl -- 10 3
```

Les appels renvoient `2` et `ok(7)`. [Guide du langage](LANGUAGE.md) :
syntaxe, portée de K/2 et diagnostics. Pour le corpus du frontal après
construction, sur chaque hôte : `lake env lean -DwarningAsError=true --run TestCompiler.lean`.

### Pilote interne K/2 vers C — Ubuntu x64/WSL 2 seulement

Dans le dépôt de développement, `NATIVE-LINUX.md` décrit la convention
C interne et la validation V6, `BUILD-PILOT-LINUX.md` la commande de
construction ELF et `NATIVE-LINUX-3D.md` les sorties et sites. Ces
documents et le pilote ne sont pas dans les paquets de sources historiques.

Hors CLI et paquets : `tools/PilotMaximum.lean` abaisse en C les corps et
contrats effectivement parsés et typés par K/2, à partir d'une source sans
imports. L'entrée historique `Demo::maximum` conserve son fragment : deux
paramètres `I32`, retour `I32`, exactement deux `ensures` sans `requires` ;
littéraux `I32` et `Bool`, noms locaux, `if`, `>=` signé, `=`, `and` et `or`
stricts. Les entrées explicites `Precise::successor` et
`Precise::incrementOrKeep` prennent un seul `I32`. Leur fragment ajoute `<`
signé, `+` vérifiée, `implies` court-circuitée, `ok`, `error`, `case` et
l'égalité sur `Result<I32, motif unique>`. Le seul appel admis est de
`Precise::incrementOrKeep` vers `Precise::successor`.

Le pilote inspecte tous les sous-arbres de la fermeture, y compris les
branches non prises. À l'exécution, seules les visites effectives sont
décomptées du budget commun de 100 000, partagé entre appelant et appelé.
Chaque appel vérifie les préconditions, exécute le corps puis vérifie les
postconditions, dans l'ordre K/2 et avec arrêt sur la première faute. Les
fonctions non appelées ne sont pas abaissées. Pas de références globales,
d'appels généraux, de `Result` imbriqués, d'`as_int`, d'enregistrements ni de
tables.

Depuis le dépôt ouvert sous Ubuntu, sur la chaîne préexistante (Python 3.11
ou ultérieur) et sans élévation, réseau ni installation :

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
work=$(mktemp -d -p "$HOME" pendula-elf.XXXXXXXX)
mkdir "$work/tools"
cp -r Pendula examples examples-precise lakefile.toml lake-manifest.json lean-toolchain "$work/"
cp tools/PilotMaximum.lean tools/test-pilot-maximum.py tools/test-pilot-observation.py "$work/tools/"
(
  set -euo pipefail
  cd "$work"
  lake --no-cache --rehash build +Pendula.Eval
  python3 tools/test-pilot-observation.py observation-evidence
  python3 tools/test-pilot-maximum.py evidence
  find evidence observation-evidence -type f -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS
)
```

Le corpus conserve les commandes, les entrées mutées, les attendus, les sorties,
les statuts, le C, les objets, les ELF et leur inspection `readelf` dans
`evidence`. Il confronte les 31 attendus littéraux à `UnitK.run` et à l'ELF
ou au refus d'émission prévu. Les essais de transport V6, séparés, n'exercent
que des entrées inertes et un petit ELF de test.
Pour émettre le C ou interroger l'oracle :

```sh
lake --no-cache env lean -DwarningAsError=true --run tools/PilotMaximum.lean emit examples/Demo.pdl
lake --no-cache env lean -DwarningAsError=true --run tools/PilotMaximum.lean emit Precise::successor examples-precise/Precise.pdl
lake --no-cache env lean -DwarningAsError=true --run tools/PilotMaximum.lean oracle Precise::incrementOrKeep examples-precise/Precise.pdl -- 2147483647
```

Le C sort sur stdout uniquement si l'abaissement réussit ; un refus reçoit
un diagnostic sur stderr. Les arguments de l'ELF sont en décimal signé
(`-` facultatif, chiffres ASCII), plus restrictif que le décodeur de `UnitK.run`.

Le harnais produit ses ELF directement dans un dossier de campagne privé
neuf, hors Git. Après validation de la construction, `images.jsonl` fixe le
SHA-256 attendu. Avant chaque lancement direct, sans shell, il relit cette
copie et refuse de la lancer si elle est illisible ou si l'empreinte diffère.
`commands.jsonl` indique la provenance privée, les empreintes attendue et
observée, le lancement, le délai (120 s pour le vrai pilote), le statut ou le
signal quand connu, la classe d'observation et les fichiers stdout/stderr
bruts, même en cas d'échec. Ce contrôle local détecte un remplacement
accidentel ; il n'authentifie pas une référence, ne protège pas contre une
modification concurrente et n'atteste pas l'image chargée.

Une observation admise exige exactement un objet JSON UTF-8 terminé par LF,
sans champ dupliqué, avec stderr vide et un statut compatible. Le statut 0
porte `{"value":3}` pour les entrées scalaires ou, pour `Precise::successor`,
`{"kind":"ok","value":1}` ou `{"kind":"error","reason":"Limit"}` (issue
métier normale, sans charge). Une valeur `I32` est un entier dans sa plage,
jamais un booléen. Le statut 1 porte uniquement un diagnostic admis par le
protocole, sans valeur ; la fonction, la clause et le site restent ceux du
pilote, quand K/2 les fournit. Un refus de lancement, un signal, un délai,
une sortie absente, tronquée, surnuméraire, mal formée ou un statut
incompatible ne donnent aucun résultat K/2. Le harnais conserve les faits
bruts sans déduire une cause OS ou chargeur de leur texte.

Ne pas versionner les artefacts générés. Ni le protocole, ni le C, ni la
convention d'appel ne sont publics. Aucun essai Windows, aucune qualification
J3 et aucune preuve du natif.

### Manipuler une valeur composée

Le module [Capteur](examples-records/Capteur.pdl) associe un numéro à une
[lecture](examples-records/Mesures.pdl) composée d'un entier et d'un booléen.
Les champs se lisent dans les fonctions **et** les contrats, par exemple
`s.lecture.valeur`. Le type porte le nom de son module.

```powershell
.\pendula.ps1 run Capteur::relever examples-records\Mesures.pdl examples-records\Capteur.pdl '--' 7 -2 true
```

```sh
bash pendula.sh run Capteur::relever examples-records/Mesures.pdl examples-records/Capteur.pdl -- 7 -2 true
```

Résultat : `Capteur::Releve{numero:7,lecture:Mesures::Lecture{valeur:-2,valide:true}}`.
Cette valeur peut être passée entre apostrophes en un seul argument à
`Capteur::extraire` (résultat `-2`) ou `Capteur::lire` (résultat `ok`).
Changer `true` en `false` fait renvoyer `error(Invalide)` par `lire`.
Pour prouver la bibliothèque, utiliser `examples-records` dans les commandes
de preuve ci-dessous et un nouveau fichier `records.pcert`.

## Décision d'architecture du 21 décembre 2026

Le premier compilateur est écrit en Lean 4.37.1. L'objectif est de le réécrire
en Pendula quand le langage saura compiler son propre frontal. Ce choix
d'amorçage est distinct de celui du noyau de preuve.

**Lean est transitoire.** Une fois l'outil Pendula terminé, nous implémenterons
un noyau logique propre à Pendula pour remplacer Lean comme vérificateur de
référence. Ce noyau sera distinct de Pendula K, qui représente les programmes.

Avant la bascule, il faudra justifier la solidité des règles et comparer les
deux noyaux sur les mêmes énoncés, preuves et cas de refus sous Windows et
Linux. Une divergence inexpliquée bloquera le remplacement. L'accord sur un
corpus ne prouve pas à lui seul la solidité du nouveau noyau.

## Prouver les contrats K/2

Après la construction ci-dessus, depuis la même racine avec un fichier de
sortie neuf, sous PowerShell :

```powershell
$pkg = lake env lean --run Main.lean snapshot examples-precise .
if ($LASTEXITCODE -ne 0) { throw 'Capture impossible' }
lake env lean --run Main.lean prove $pkg precise.pcert examples-precise
if ($LASTEXITCODE -ne 0) { throw 'Profil strict non établi' }
lake env lean --run Verify.lean $pkg precise.pcert examples-precise
```

Sous Ubuntu :

```sh
p=.lake/build/bin/pendula
pkg=$("$p" snapshot examples-precise .) &&
"$p" prove "$pkg" precise.pcert examples-precise &&
lake env lean --run Verify.lean "$pkg" precise.pcert examples-precise
```

Le profil strict local exige une entrée admissible, le retour conforme sur
tout le domaine, la définition des postconditions et l'unicité de la réponse.
`publication=NO` reste obligatoire. Pour le corpus 1E :
`lake env lean -DwarningAsError=true --run TestProof.lean`.

### Choisir le diagnostic

Après avoir [désigné les trois entrées dans `pendula.verify.json`](DIAGNOSTICS.md#sélection-explicite-sans-arguments),
utiliser ces commandes avec le lanceur de l'hôte (`lake env lean --run Main.lean`
sur Windows, `.lake/build/bin/pendula` sur Ubuntu) à la place de `pendula` :

```text
pendula verify
pendula verify --verbose
pendula verify --format json
pendula verify --verbose --format json --lang en
pendula verify --format json --schema-version 1.0
```

Pour les rapports scalaires, JSON 1.2 est le format demandé par défaut ;
la dernière commande sélectionne la forme historique 1.0. Les rapports
d'enregistrements et de tables conservent leurs formats 1.1 et 1.3.

Le premier mode indique où intervenir. Le deuxième expose aussi l'énoncé
contrôlé. Le JSON est disponible aux deux niveaux. `diff OLD.pds NEW.pds`
vérifie la préservation des contrats ; `mutations OLD.pds MUTANT_DIR`
compare aussi les comportements. Pour le corpus 1F :
`lake env lean -DwarningAsError=true --run TestDiagnostics.lean`.

## Rejouer la preuve historique K/1

Lancer les commandes depuis ce dossier, avec une copie de confiance de
`Replay.lean` et la distribution officielle de Lean **4.37.1**. Le certificat
est une donnée, jamais du code Lean à lancer. Aucune dépendance à Lake, à une
extension, au réseau ou à un modèle d'IA pendant le rejeu.

### Windows x64 (PowerShell, installation locale de cette session)

```powershell
$lean = '..\.pendula-tools\lean-4.37.1-windows\bin\lean.exe'
$env:PENDULA_CERT = 'certificates\maximum.pcert'
& $lean '-DElab.async=false' '-DwarningAsError=true' Replay.lean
if ($LASTEXITCODE -ne 0) { throw 'Rejeu non accepté' }
& $lean '-DwarningAsError=true' --run TestReplay.lean
if ($LASTEXITCODE -ne 0) { throw 'Corpus non conforme' }
```

### Linux x64

Suivre [le protocole de qualification](QUALIFICATION.md) sous Ubuntu x64
(WSL 2 accepté). Une fois le `bin` de la distribution épinglée dans le
chemin de recherche, depuis le dossier Pendula :

```sh
PENDULA_CERT=certificates/maximum.pcert lean -DElab.async=false -DwarningAsError=true Replay.lean
lean -DwarningAsError=true --run TestReplay.lean
```

Contrôler séparément le statut de chaque commande. Un rejeu local positif
demande **à la fois** un retour nul, aucune erreur et la ligne exacte :

```text
PENDULA J1a K/1 max-i32 if-ge a b MAX-1 MAX-2 CHECKED axioms=#[] lean=4.37.1 publication=NO
```

Le corpus doit confirmer les refus autant que les succès. Un échec
d'infrastructure, une sortie vide ou partielle ou un arrêt de Lean ne
permettent jamais de conclure que la propriété est vraie ou fausse.

## Lire le dossier

- [Profil K/1 et preuve du maximum](PROFILE.md) : sujet et règles de confiance.
- [Qualification J1a](QUALIFICATION.md) : versions, procédure, preuves restant à recueillir.
- [Contribuer](CONTRIBUTING.md) et [instructions pour les agents](AGENTS.md).

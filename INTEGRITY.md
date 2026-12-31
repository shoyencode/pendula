# Pendula 1D — À quelles sources s'applique ce résultat ?

La commande `snapshot` produit une candidature fermée. `compare` vérifie la
fraîcheur des sources. `check` exige aussi une référence approuvée par une
autorité distincte. Aucune de ces commandes ne produit ou ne valide une
preuve de programme. Le profil est limité aux **bibliothèques K/2**.

Les mêmes paquets peuvent être soumis à [Pendula Proof](PROOF.md).
`proof=none` reste le statut de la capture et de la vérification OpenSSH ;
une preuve K/2 possède son propre profil et ne confère aucune approbation.

## Parcours local sans clé

Depuis la racine de Pendula après la [construction du frontal](README.md),
utiliser un dossier source ne contenant que les fichiers `.pdl` du projet et
un dossier de sortie distinct, existant. Exemple sur Windows (PowerShell) :

```powershell
$pkg = lake env lean --run Main.lean snapshot examples .
if ($LASTEXITCODE -ne 0) { throw 'Capture impossible' }
lake env lean --run Main.lean rebuild $pkg
lake env lean --run Main.lean compare $pkg examples
lake env lean --run Main.lean reference $pkg demo 1 proposition.pdr
```

Sous Ubuntu x64 (WSL 2 accepté), depuis la copie de construction Linux :

```sh
p=.lake/build/bin/pendula
pkg=$("$p" snapshot examples .) &&
"$p" rebuild "$pkg" &&
"$p" compare "$pkg" examples &&
"$p" reference "$pkg" demo 1 proposition.pdr
```

Le fichier de proposition **ne doit pas déjà exister**. Le projet `demo`
et sa génération `1` ne sont que des exemples. Ne pas rediriger la sortie
texte du terminal pour fabriquer un fichier à signer : `reference` écrit
directement les octets UTF-8 avec fins de ligne LF.

### Ce qui est identifié

| Objet | Identité et conséquences |
|---|---|
| `<sha256>.pds` | JSON canonique incluant les noms triés, le texte UTF-8 intégral de chaque fichier et le profil de construction. Le nom est le SHA-256 des octets du paquet. Celui-ci contient les sources, à protéger comme le projet. |
| `subject` | SHA-256 du rendu K/2 reconstruit, sans le saut de ligne du terminal. Une conversion LF/CRLF modifie le paquet, pas nécessairement le sujet logique. |
| `module … key=…` | Clé de chaque module calculée à partir du profil, de son nom de fichier, de son texte et des clés de ses imports directs. Toute modification remonte ainsi aux importateurs transitifs. |
| `reference` | SHA-256 du texte approuvé. Contient projet, génération, portée, version du frontal, version et révision de Lean, politique, cible, modules, imports, signatures, clauses typées, définitions et valeurs constantes. Les corps de tous les modules importés sont inclus. |

Les corps des fonctions des modules non importés sont volontairement absents
de la référence métier. En modifier un change l'instantané, impose une
reconstruction et invalide le résultat précédent. Cela ne nécessite pas une
nouvelle approbation si la promesse est inchangée. **Un corps erroné peut
donc être compatible avec une référence signée** : il restera à prouver.

**Extension 2A.** Une unité déclarant des enregistrements utilise
`front=2A.1` et `policy=pure-records-v1`. Le lecteur détermine le profil
d'après les sources du paquet et refuse une substitution. Les unités sans
déclaration `record` gardent le profil historique. Les noms qualifiés des
types, les champs ordonnés et leurs types sont inclus dans K et dans la
référence, même lorsque la signature d'une fonction paraît inchangée.
Modifier un type importé invalide aussi les clés des modules dépendants.

Chaque profil fixe une seule sémantique, sans option de cible alternative, axiome
utilisateur, dépendance réseau ni bibliothèque implicite du langage. Le champ
`host` distingue les exécutions de l'outil ; le paquet reste portable. Le
numéro du frontal identifie une révision de règles, pas une attestation
d'intégrité de l'exécutable lui-même.

## Capture et reconstruction

- Inventaire plat, non vide, noms ASCII formés de lettres, chiffres, `_`
  et `-` avant `.pdl`. Refus des collisions de casse, des noms de périphériques
  Windows, des sous-répertoires, liens symboliques, liens physiques multiples,
  entrées illisibles et autres extensions. Les modules doivent tous être présents.
- La racine et ses parents doivent être des répertoires ordinaires. Sous Windows,
  la voie 1G contrôle aussi les attributs de redirection (`ReparsePoint`) avec
  PowerShell et .NET : une jonction peut apparaître comme un répertoire pour
  Lean. Un échec de lecture de ces attributs bloque le contrôle.
- `snapshot` lit une copie en mémoire, la compile puis compare une nouvelle
  lecture de l'inventaire avec celle-ci. Un changement détecté bloque la capture.
  Le paquet est publié sans écrasement par création d'un lien physique temporaire
  sur le même volume. Utiliser un volume qui prend cette opération en charge.
- Le répertoire de travail n'est **pas** un instantané atomique du système
  de fichiers. Deux lectures égales ne détectent pas toutes les éditions
  concurrentes. La candidature est le **paquet fermé** à examiner, jamais la
  promesse que le répertoire entier a eu cet état à un instant donné. Utiliser
  une source figée par l'opérateur pour une capture à point unique.
- `rebuild` relit le paquet comme données uniquement. Il en contrôle le format,
  le profil et l'identité, et reconstruit les modules et le sujet sans réutiliser
  de verdict ni ouvrir des chemins fournis par le paquet. Il n'a pas besoin des
  sources courantes. Un même nom de paquet avec des octets différents est refusé.
- `compare` et `check` rapprochent le paquet et l'inventaire courant.
  `STALE` indique les ajouts, retraits, modifications et les chaînes d'import
  touchées, même si le nouveau code ne se compile plus. La réutilisation doit
  passer par un nouveau contrôle, pas par la lecture d'un ancien message.
  Il n'y a pas encore de cache persistant : les clés ne sont pas des preuves.

## Référence externe et OpenSSH

Le format de référence historique ne couvre pas les déclarations de table.
Pour une bibliothèque 2E reconstruite, `reference` et `check` renvoient
`TABLE_UNSUPPORTED` (code 2, JSON 1.3), sans écrire de proposition ni
consulter l'autorité. La capture et le rejeu local K/2 restent distincts.
Pour identifier ce profil, `check` relit et reconstruit d'abord la capture.
Si la capture et l'autorité sont toutes deux indisponibles ou invalides,
l'échec de capture prime, y compris sur le chemin historique.

Seul l'opérateur administre l'autorité. Le CLI ne choisit ni clé ni chemin
depuis le paquet, une variable du projet ou un argument de `check`. Le
répertoire de confiance est `C:\Program Files\Pendula\K2` sous Windows,
`/etc/pendula/k2` sous Linux. Il doit appartenir à l'autorité, hors de
l'espace de l'agent, avec ses parents protégés et sans redirection. L'outil
ne le crée pas. Sans lui, `check` échoue avec `AUTHORITY_UNAVAILABLE`.

**Préparation humaine, séparée du frontal** :

1. Vérifier le projet et la génération, les exemples métier, les clauses
   et les définitions importées. Examiner le contenu intégral de la proposition
   `.pdr` depuis une copie de confiance. Ne pas l'approuver automatiquement.
2. Avec l'outil standard `ssh-keygen -Y sign`, signer les octets exacts sur
   le poste de l'approbateur, dans l'espace de noms `pendula-k2-reference-v1`.
   La clé privée reste hors de l'outil et du compte de l'agent. Aucune commande
   Pendula ne signe un document ou n'inscrit un approbateur.
3. Déployer ensemble les quatre fichiers suivants côté autorité, en lecture
   seule pour l'utilisateur du compilateur. La politique locale fait foi pour
   la génération et la date d'expiration ; ne pas réutiliser une génération
   pour une autre décision.

| Fichier externe | Contenu |
|---|---|
| `policy.json` | Objet JSON : `project` (nom ASCII), `generation` (entier positif exact), `expires` (seconde Unix UTC, borne exclusive). |
| `allowed_signers` | Fichier OpenSSH de clés **publiques** habilitées pour le principal exact `pendula-reviewer`. Restreindre les espaces de noms à `pendula-k2-reference-v1` ; ne pas utiliser de principal générique. |
| `reference.pdr` | Texte approuvé inchangé, avec la génération et le profil signés. |
| `reference.pdr.sig` | Signature détachée OpenSSH correspondante. |

4. Lancer `lake env lean --run Main.lean check $pkg examples` sous PowerShell,
   ou `"$p" check "$pkg" examples` sous Ubuntu. `check` contrôle l'échéance,
   la signature, le projet et la génération, reconstruit le texte attendu
   et exige l'égalité exacte. Il relit l'autorité, le paquet et les sources
   avant de conclure. Pour révoquer une clé, l'opérateur la retire du fichier
   protégé et remplace la politique expirée ou révoquée.

Seuls un statut nul **et** `REFERENCE_MATCH` sur la bonne identité attestent
cette correspondance. `SOURCES_MATCH` n'a contrôlé aucune signature.
`SIGNATURE_REJECTED`, `AUTHORITY_EXPIRED`, `AUTHORITY_CHANGED`,
`REFERENCE_MISMATCH`, `PROFILE_CHANGED`, `SNAPSHOT_CHANGED`, `SNAPSHOT_ID`,
`STALE`, ou toute erreur de lecture ou d'outil bloquent le contrôle. Un
résultat positif reste `proof=none publication=NO`. Ne pas l'utiliser comme
verdict de preuve, même si le certificat K/1 du maximum est valide.

**Confiance résiduelle.** L'opérateur fournit une installation de confiance,
une horloge fiable et une politique à jour. Un agent qui peut remplacer le
contrôleur, les outils système ou l'autorité n'est pas isolé par ce mécanisme.
Un contrôle local ne détecte pas la révocation distante d'une clé tant que
l'autorité hors ligne n'est pas mise à jour. L'empreinte utilise SHA-256 de
.NET via Windows PowerShell ou `sha256sum` sous Ubuntu ; les signatures sont
contrôlées par OpenSSH système. Pas de lecture de clé privée par Pendula.

## Corpus local

`lake env lean -DwarningAsError=true --run TestIntegrity.lean` utilise uniquement
des clés de test éphémères générées par OpenSSH dans un dossier privé temporaire.
La clé privée est supprimée avant le contrôle. Ce corpus n'installe rien dans
l'autorité réelle et ne signe aucun fichier du projet.

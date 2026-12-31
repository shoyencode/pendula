# Pendula 2A — installation locale et réception hors ligne

Deux paquets **de sources**, un par hôte x64. L'installation construit les
modules sur place. Sous Windows, la CLI passe par `lean --run`, sans WSL,
droits administrateur ni `pendula.exe`. Sous Ubuntu (WSL 2 accepté), la CLI
complète utilise l'exécutable Linux compilé localement. Sur les deux hôtes,
`verify` utilise le lecteur `Verify.lean` indépendamment de la recherche.
Les propriétés contrôlées portent sur **K/2**, pas sur un binaire applicatif.

## Préparer l'hôte

1. Disposer de **Lean 4.37.1** et de son Lake dans la même distribution,
   révision `6be762c4573d467cf3159beda61a8e74cc269a36`. Les archives et
   empreintes de référence sont dans [QUALIFICATION.md](QUALIFICATION.md).
   Les préparer séparément avant de passer hors ligne. Le manifeste Lake
   n'a aucune dépendance de paquet. Ne pas utiliser un gestionnaire qui
   télécharge la chaîne lors de l'exécution.
2. Utiliser PowerShell Windows 5.1 et les bibliothèques ZIP de .NET, ou
   Bash, GNU tar, gzip, coreutils, diff et awk sur Ubuntu. Prévoir OpenSSH
   (`ssh-keygen` système) pour le profil complet. Les essais n'installent
   aucune autorité. Choisir un volume local avec liens physiques, des
   répertoires privés accessibles en écriture et un espace temporaire.
3. Partir d'une copie de confiance des outils d'installation : `tools/files.txt`
   et le script `tools/bundle.ps1` ou `tools/bundle.sh` de la même révision.
   L'opérateur doit connaître le SHA-256 attendu par un canal indépendant.
   Calculer celui de l'archive reçue et le réutiliser sans comparaison
   ne l'authentifie pas. Aucune clé personnelle n'est demandée.

## Installer

Les noms d'archive sont libres. Remplacer la valeur de `sha` par les
64 chiffres hexadécimaux attendus. Définir le chemin de Lean selon le poste.
Les exemples ne changent que le terminal courant. Les dossiers cibles
ne doivent **pas** exister. Les chemins relatifs d'installation se rapportent
au terminal ; une fois installé, le lanceur résout les chemins des données
depuis sa propre racine, même si on l'appelle depuis ailleurs.

### Windows x64, PowerShell

```powershell
$env:PENDULA_LEAN_HOME = "$HOME\.pendula-tools\lean-4.37.1-windows"
$env:Path = "$env:PENDULA_LEAN_HOME\bin;" + $env:Path
$sha = '<SHA256 Windows attendu>'
$pkg = '.\pendula-2a-windows-x64.zip'
.\tools\bundle.ps1 install $pkg $sha "$HOME\Pendula 2A"
if ($LASTEXITCODE -ne 0) { throw 'Installation impossible' }
.\tools\bundle.ps1 install $pkg $sha "$HOME\Lecteur 2A" reader
if ($LASTEXITCODE -ne 0) { throw 'Lecteur indisponible' }
Set-Location -LiteralPath "$HOME\Pendula 2A"
.\pendula.ps1 doctor
.\pendula.ps1 run Demo::maximum examples\Demo.pdl '--' 2 3
```

PowerShell consomme le séparateur `--` des scripts s'il n'est pas cité :
écrire **`'--'`** pour `run`. Ne pas changer la politique d'exécution si
le poste interdit les scripts. La [voie Lean documentée](README.md)
reste utilisable depuis une copie de confiance.

### Ubuntu x64, Bash

```sh
export PENDULA_LEAN_HOME="$HOME/.pendula-tools/lean-4.37.1-linux"
export PATH="$PENDULA_LEAN_HOME/bin:$PATH"
sha='<SHA256 Linux attendu>'
pkg=./pendula-2a-linux-x64.tar.gz
bash tools/bundle.sh install "$pkg" "$sha" "$HOME/Pendula 2A" &&
bash tools/bundle.sh install "$pkg" "$sha" "$HOME/Lecteur 2A" reader &&
cd "$HOME/Pendula 2A" &&
bash pendula.sh doctor &&
bash pendula.sh run Demo::maximum examples/Demo.pdl -- 2 3
```

Sous WSL 2, installer dans le système de fichiers Linux. Ne pas échanger
les dossiers `.lake` entre hôtes. Dans les deux exemples, le dernier appel
doit afficher `3`. Conserver les entrées de confiance séparées des données
à vérifier. Pour les autres commandes, remplacer `pendula` dans
[DIAGNOSTICS.md](DIAGNOSTICS.md) par `.\pendula.ps1` ou `bash pendula.sh`.

**Diagnostic.** `doctor` indique hôte, rôle, chemins, profil et version de
Lean. Il vérifie la présence des notices, OpenSSH pour le profil complet,
le calcul d'empreinte, l'écriture temporaire avec lien physique et le
chargement du modèle. `doctor --format json` donne `proof=none`.
`P1204` : vérifier la racine de Lean (pas son sous-dossier `bin`).
`TOOLCHAIN_MISMATCH` : rétablir la révision de l'hôte. `READER_ONLY` :
utiliser le paquet complet pour produire. En cas d'échec avant le
démarrage de Lean, le rapport JSON peut manquer : refuser tout succès.

**Mise à jour.** Installer la version suivante côte à côte, reconstruire
et rejouer les preuves avec sa propre politique. Pour revenir en arrière,
réutiliser explicitement l'ancienne installation et sa chaîne compatible.
Un changement de profil ou de dépendance exige une nouvelle revue.
Une installation interrompue n'est pas utilisable : reprendre dans un
répertoire neuf et isoler la sortie incomplète. Aucun changement global du
`PATH`, du registre, des protections ou d'une autorité de signature.

## Construire les paquets

Depuis la racine de développement, vers une destination neuve par commande :

```powershell
.\tools\bundle.ps1 pack .\pendula-2a-windows-x64.zip
```

```sh
bash tools/bundle.sh pack ./pendula-2a-linux-x64.tar.gz
```

La sortie est l'empreinte du paquet. L'inventaire `tools/files.txt` est
fermé et ordonné. Le script ajoute les deux scripts de l'hôte ; le lecteur
ne reçoit que les entrées `R` et son lanceur. La liste est comparée avant
extraction. Les archives ne transportent ni données personnelles, ni
approbation, ni objets de compilation. `package.sha256` dans l'installation
identifie l'archive d'origine, sans garantir l'intégrité ultérieure du poste.
Refaire deux archives par hôte avec les mêmes outils et les mêmes octets,
et comparer les empreintes. Les formats diffèrent entre hôtes ; l'égalité
attendue entre hôtes porte sur les sujets, certificats et faits du rapport.
Ne pas en déduire la reproductibilité bit à bit des exécutables.

## Réception automatisable, sans forge

Utiliser quatre dossiers de sortie **neufs**. Les chemins en majuscules
ci-dessous sont des paramètres à remplacer par des chemins absolus. Garder
les noms et octets des fichiers échangés. Limiter les ressources dans
l'environnement de réception et conserver journaux, versions et statuts.

| Voie | Depuis | Commande |
|---|---|---|
| Windows | `full` | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean produce WIN` |
| Ubuntu | `full` | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean produce LINUX` |
| Windows | `reader` | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean replay LINUX WIN_REPLAY` |
| Ubuntu | `reader` | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean replay WIN LINUX_REPLAY` |
| Rapprochement | Une installation de confiance | `lake --no-cache env lean -DwarningAsError=true --run TestRelease.lean compare WIN LINUX WIN_REPLAY LINUX_REPLAY` |

`produce` lance les corpus K/1, 1C–1F et 2A, exerce la CLI, capture les
trois bibliothèques et produit les certificats. `replay` exige le lecteur
sans `Main`, `Search` ni `Comparison` et les données de l'autre hôte.
Les deux voies exigent `PROVED` pour la variante précise et pour les
trois fonctions de `examples-records`, `P1001` pour
le contrat faible, `STALE` face à d'autres sources et `CERT_REJECTED`
pour un certificat d'un autre sujet. Les deux certificats scalaires doivent
conserver les empreintes de la réception 1G-A01. Pour les enregistrements,
la recette contrôle aussi la disposition des champs, les étiquettes des
clauses et les quatre obligations de chaque fonction. Les deux voies écrivent `receipt.json` à la
fin seulement. Le temps `doctorMs` inclut le démarrage et le diagnostic ;
les durées des preuves sont mesurées séparément, lancement compris.

Chaque étape doit réussir. Une voie manquante, un échec inattendu ou
une divergence bloque le rapprochement. `LOCAL_REPORTS_MATCH` ne prouve
ni l'origine des journaux ni la correction d'un binaire. L'opérateur doit
protéger les sorties, refaire les constructions et contrôler l'isolement
réseau. La recette locale n'est pas une CI distante ni une autorisation
de publication.

## Provenance et limites de redistribution

Le projet n'a pas encore de licence de diffusion choisie par le commanditaire.
**Usage local uniquement.** Les outils externes ne sont pas redistribués.
Les fichiers `LICENSE` et `LICENSES` des deux installations Lean 4.37.1
mentionnent notamment Apache-2.0, les exceptions LLVM, la GNU C Library
et GNU MP sous LGPL. Ce relevé ne décide pas quelles bibliothèques sont
effectivement liées à un binaire. Conserver les notices originales.
Avant diffusion, faire examiner par le responsable licences les composants
livrés, attributions, droits sur les sources et conditions de remplacement.
La revue indépendante du contrôleur et la décision J1 restent distinctes.

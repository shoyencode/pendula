# 3C — Construction locale du pilote ELF Linux

Commande privée, hors CLI et hors [paquets de sources `full` et `reader`](DISTRIBUTION.md).
Elle prend une seule source `.pdl` et une seule racine. Le contrat
[3A](NATIVE-LINUX.md) définit l'admission et le lanceur ; la construction
ne recopie ni le frontal ni le filtre. Les seules racines que l'émetteur
sélectionne sont `Demo::maximum`, `Precise::successor` et
`Precise::incrementOrKeep`.

## Utiliser la chaîne locale

Depuis la racine d'une copie Git Linux de confiance, utiliser Git, Python
3.11 ou ultérieur, la distribution locale Lean 4.37.1 (avec Lake), GCC et
binutils (`ld.bfd`, `readelf`) déjà disponibles. Ne pas employer un lanceur
qui téléchargerait Lean. Sous WSL 2, garder les sources et les sorties
sur le système de fichiers Linux, sans réutiliser les objets Lake Windows.

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
lake --no-cache --rehash build +Pendula.Eval
# Continuer seulement si Lake a réussi.
delivery=$(mktemp -d -p "$HOME" pendula-3c.XXXXXXXX)
python3 tools/build-pilot-linux.py --entry Demo::maximum \
  --source examples/Demo.pdl --out "$delivery/maximum"
python3 tools/build-pilot-linux.py --entry Precise::successor \
  --source examples-precise/Precise.pdl --out "$delivery/successor"
python3 tools/build-pilot-linux.py --entry Precise::incrementOrKeep \
  --source examples-precise/Precise.pdl --out "$delivery/keep"
```

Le parent de `--out` doit exister hors de toute copie Git, et `--out`
ne doit pas exister, même vide. Le dossier neuf est créé en mode `0700`
(éventuellement plus restrictif selon l'`umask`) ; une seconde tentative
ne le réutilise pas. Fixer la révision Git, les sources et l'environnement
avant de lancer la construction. Le SHA de `HEAD` n'identifie pas à lui
seul une copie modifiée : consulter aussi `git-status.stdout` et
l'empreinte du `.pdl`. Le chemin `--source` est transmis tel quel à
l'émetteur, donc il peut se retrouver dans les diagnostics incorporés.

## Lire le dossier privé

1. `build.json` (`formatVersion: 1`) consigne l'hôte, `HEAD`, la racine,
   le chemin et le SHA-256 de la source, et les SHA-256 du C, de l'objet
   et de l'image présents. Une seconde lecture de la source après une
   construction réussie détecte un changement visible de ses octets ;
   elle ne constitue pas un instantané atomique.
2. `commands.jsonl` relie chaque phase à son répertoire courant, ses
   arguments, le chemin d'outil sélectionné par `PATH`, son statut
   (ou `null` en cas de non-lancement ou délai) et ses flux bruts.
   Les journaux de version couvrent Git (révision et état de la copie),
   Lake, Lean, GCC, le `ld.bfd` indiqué par GCC et `readelf` ; la version
   de Python est dans `build.json`. Le délai de 120 s est par commande,
   pas un changement du budget K/2.
3. L'émission, GCC C11 en objet (`-O0 -g -Wall -Wextra -Werror
   -pedantic`) et la liaison GCC avec `-fuse-ld=bfd` sont des commandes
   distinctes. Les rapports `pilot.o-readelf.stdout` et
   `pilot.elf-readelf.stdout` conservent les en-têtes, segments, sections
   dynamiques, symboles et relocalisations disponibles. L'objet doit être
   `REL`, l'image `DYN` ou `EXEC` avec l'interpréteur déclaré
   `/lib64/ld-linux-x86-64.so.2`, tous deux ELF64 x86-64. Les entrées
   `NEEDED` et les chemins dynamiques, s'ils existent, sont déclaratifs ;
   aucune dépendance chargée n'est observée.

Consommer une image seulement si la commande retourne **0** et le
rapport complet indique `status: "built"` ; stdout donne alors
le chemin de `pilot.elf`. En cas de refus, la commande retourne **1**,
ne publie pas de chemin sur stdout et indique la phase sur stderr.
`build.json`, s'il a pu être écrit, indique `status: "refused"` et la
phase de l'échec. `pilot-emit.stderr` conserve le diagnostic original,
avec site, propriétaire et clause si l'émetteur les fournit. Un refus
d'émission ne produit ni C, ni objet, ni ELF ; un échec ultérieur peut
laisser des fichiers intermédiaires (y compris une image non validée),
conservés comme pièces et non comme résultats. Un rapport manquant,
incomplet ou interrompu ne vaut pas succès.

Le dossier n'embarque ni outils ni bibliothèques. La commande ne lance
pas l'ELF, ne qualifie pas sa redistribution et ne prouve ni équivalence
K/2–ELF, ni reproductibilité octet pour octet, ni identité des objets
chargés. Les chemins et l'environnement influencent les pièces. Les
preuves [K/2](PROOF.md) et les contrôles de référence restent séparés.
Le seul environnement éprouvé ici est Ubuntu x86-64 sous WSL 2 ; aucun
verdict 3D ou J3 n'en découle.

## Rejouer les contrôles 3C

Dans une copie propre, après la même construction Lake, avec trois
destinations neuves dans un parent privé extérieur au dépôt :

```sh
python3 -B tools/test-build-pilot-linux.py "$delivery/build-tests"
python3 -B tools/test-pilot-maximum.py "$delivery/pilot"
python3 -B tools/test-pilot-observation.py "$delivery/observation"
```

Le premier contrôle confronte les trois images de la commande aux
attendus littéraux et à l'oracle `UnitK.run`, puis vérifie le refus hors
fragment, un unique échec de compilation GCC sur un en-tête absent et
les refus de destination. Les deux autres conservent les corpus de
31 attendus et 29 essais de collecte V6, sans changer leurs oracles.

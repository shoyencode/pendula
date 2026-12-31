# 5B — verrou local et reconstruction hors ligne

Expérience privée Linux, hors CLI et paquets : `tools/LocalLock5B.lean`
utilise directement l'instantané `.pds` canonique de 1D comme verrou
versionné. Il n'y a ni registre, ni résolution de versions, ni téléchargement,
ni nouveau format de paquet. Le jeu sélectionné est **tout** le contenu du
dossier plat : modules transitifs et modules indépendants compris. Le frontal
existant vérifie leur fermeture et leur typage ; les noms et octets UTF-8
sont conservés, y compris les fins de ligne.

## Confiance et sélection

`freeze` crée une **candidature**, pas une approbation. L'opérateur examine
les sources et le `.pds`, puis conserve séparément l'identité et le chemin
du verrou attendu. `rebuild` exige explicitement ce fichier et le dossier de
sources choisi ; il ne cherche pas un verrou récent et n'en crée pas un
autre en cas de divergence. Le nom du `.pds` doit être le SHA-256 de ses
octets canoniques. Un remplacement sous ce nom est refusé ; choisir
explicitement un autre verrou est une autre référence, non une approbation.
Une empreinte locale ne prouve ni origine ni autorité. La vérification
OpenSSH d'une référence métier est séparée ; les deux ne sont pas des preuves.

## Commandes Ubuntu

Depuis une copie de confiance construite avec Lean/Lake 4.37.1 déjà présents,
sans réseau ni installation, choisir des chemins **absolus**. `LOCK_DIR` et
`DEST` ne doivent pas exister ; leurs parents doivent déjà exister. Par
exemple, avec un dossier privé `WORK` déjà créé et le jeu `examples` de la
copie courante :

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
lake --no-cache --rehash build +Pendula.Snapshot
SOURCE="$(pwd)/examples"
LOCK_DIR="$WORK/verrou candidat"
DEST="$WORK/reconstruction"
lake --no-cache env lean -DwarningAsError=true --run tools/LocalLock5B.lean freeze "$SOURCE" "$LOCK_DIR"
```

Le résultat JSON contient `snapshot`, `subject` et les clés `modules`. Après
examen indépendant, remplacer ci-dessous `IDENTITE_APPROUVEE` par l'identité
explicitement conservée par l'opérateur, sans choisir automatiquement un
fichier présent dans le dossier :

```sh
LOCK="$LOCK_DIR/IDENTITE_APPROUVEE.pds"
lake --no-cache env lean -DwarningAsError=true --run tools/LocalLock5B.lean rebuild "$SOURCE" "$LOCK" "$DEST"
```

Comparer les identités du JSON à la référence retenue. La restitution écrit
les fichiers depuis le `.pds`, reconstruit réellement le dossier obtenu avec
`Snapshot.prepare`, et compare identité, rendu K/2 et clés de modules. Elle
recontrôle ensuite la candidature, le verrou et la restitution. Les clés
utilisent celles de `Snapshot.moduleKeys`, y compris les imports transitifs :
ce sont des identifiants de candidats, **pas** des preuves ni une promesse
qu'un cache est valide. En cas de sources périmées, `STALE` indique les
fichiers et chaînes d'utilisateurs invalidés selon le graphe du verrou,
même si les sources modifiées ne compilent plus.

Le processus renvoie 0 et un objet JSON seulement après tous les contrôles.
Tout autre statut, toute interruption ou sortie manquante est un échec,
sans résultat exploitable ; les diagnostics sont sur stderr et identifient
l'hôte, `clause=local-lock` et la branche `freeze` ou `rebuild`. Un échec
après création peut laisser un dossier incomplet : l'isoler et choisir un
nouveau nom, sans le réutiliser. `SOURCE_NAME`, `SOURCE_ROOT`,
`NOT_REGULAR`, `PROFILE_CHANGED`, `SNAPSHOT_ID`, `STALE`,
`OUTPUT_IN_SOURCES` et `DESTINATION_NOT_NEW` bloquent notamment l'opération. Une destination
déjà présente est distinguée d'un échec de création (`DESTINATION_CREATE`).

Les dossiers créés par l'outil sont privés (mode 700), strictement neufs
et hors de l'arbre source ; les parents de destination et du verrou ne
doivent pas être des liens. Les noms, types de fichier, liens physiques et
limites d'inventaire restent ceux de 1D. L'opérateur doit protéger les
parents, le verrou, les sources et les sorties contre toute modification
concurrente, y compris par un autre processus du même compte. Les doubles
lectures ne constituent pas une capture atomique et ne protègent pas
d'une substitution concurrente de chemins. Aucun écrasement n'est autorisé.

## Corpus ciblé

Depuis la copie construite, avec `WORK` privé et `CAS` un chemin absolu neuf :

```sh
CAS="$WORK/corpus 5b"
unshare --user --map-current-user --net python3 tools/test-local-lock-5b.py "$CAS"
```

Le corpus synthétique fixe `A → B → C`, où `C::Bound` vaut 100, et une
fonction indépendante dans `Independent`. `A.pdl` utilise CRLF. Le verrou
et le sujet attendus sont des constantes du test pour Lean 4.37.1 ; la
variante bien typée avec `C::Bound = 50` change le sujet et les clés de
A, B et C, mais pas celle d'`Independent`. Il exerce aussi les refus de
jeu incomplet, ajouté ou mal nommé, de verrou remplacé et de destination
non neuve, dans les sources ou impossible à créer, ainsi que la
préservation des sources. Le corpus ne couvre pas toutes les erreurs
de chemin, de profil ou de système de fichiers.
Les observations et les données de test restent dans `CAS`. Si `unshare`
n'est pas disponible sans élévation, le signaler : ne pas prétendre avoir
isolé le réseau. Aucun essai ne qualifie J1, ne lève R6 ou n'autorise une
publication ; les observations consignées concernent Ubuntu x86-64 sous
WSL 2 uniquement.

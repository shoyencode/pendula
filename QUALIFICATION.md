# 1B — Rejeu du certificat et décision de passage à 1C

**État :** rejeu de développement concordant sur Windows 11 Entreprise x64
(build 26200) et Ubuntu sous WSL 2. Le 21 décembre 2026, le commanditaire a
accepté WSL 2 à la place d'une machine Linux physique et autorisé le frontal
expérimental 1C. Ce passage ne vaut ni revue indépendante du contrôleur, ni
qualification de redistribution, ni autorisation de publier.

## Obtenir la chaîne indépendamment

Source : [Lean 4.37.1, publication officielle](https://github.com/leanprover/lean4/releases/tag/v4.37.1),
révision `6be762c4573d467cf3159beda61a8e74cc269a36`. Lors de la préparation
connectée, récupérer l'archive de l'hôte séparément du certificat. Comparer
le SHA-256 avec la publication officielle **avant** extraction. Ne pas remplacer
une installation système. Garder `LICENSE` et `LICENSES` avec la distribution.

| Archive x86-64 | SHA-256 publié |
|---|---|
| `lean-4.37.1-windows.zip` | `9d68c16e1b2c98cc7ffd6540ffaa1c4bc58cb0690263a7d7c892fe9d329df463` |
| `lean-4.37.1-linux.zip` | `989267d989e6fa830df3106dc5fccddc97abf63e3ad9e19e697f47df62e5094c` |
| `lean-4.37.1-linux.tar.zst` (utilisée sous WSL 2) | `dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1` |

Sur Linux, vérifier l'archive avec `sha256sum lean-4.37.1-linux.zip`, la
décompresser dans un répertoire privé, sélectionner le `bin` extrait et
contrôler `lean --version` et `lean --githash`. Ne pas utiliser un gestionnaire
qui téléchargerait une chaîne au moment du contrôle. Les outils de lecture
d'archive et de calcul des empreintes ne font pas partie du certificat.

## Figer une candidature avant échange

Ces empreintes brutes Windows sont des **repères de comparaison**, pas des
approbations. L'opérateur doit examiner le contrôleur et conserver sa propre
référence en lecture seule, indépendamment des fichiers proposés par l'agent.
En cas de divergence, arrêter avant toute exécution. Pas de conversion de fins
de ligne des fichiers transférés.

| Entrée | SHA-256 de la copie Windows |
|---|---|
| `Replay.lean` | `0f82786f27458d7b5bef20f2ab061ae6ec0a55e804277104f190e2e09a0ed010` |
| `TestReplay.lean` | `1c2204a41447257d6bb88341082c473c9532cd95aed481675ae9ff045b928f53` |
| `certificates\maximum.pcert` | `a4852d411a6f83e7a3dcd61811dbefc3958eba4884f2331d91bedfcc0c464e0f` |
| `lean-toolchain` | `a06f7c65317cd9e1008ab47c3d57d9f7c096b82188dc0d7c3c0e4933ae7d3f89` |

### Protocole sur les deux hôtes

1. Employer Windows x64 et Ubuntu x64 sous WSL 2 ou Linux natif. Relever version, architecture,
   mémoire disponible et limites de processus. Sous Linux, relever `uname -m`,
   `uname -r` et la distribution. Utiliser un espace neuf, sans producteur,
   sans extension, sans fichiers `.olean` du projet ni chemin d'import local
   supplémentaire. Ne jamais exécuter un contrôleur fourni avec une preuve
   sans l'avoir qualifié séparément.
2. Contrôler les empreintes des quatre entrées ci-dessus, via `Get-FileHash`
   sur Windows ou `sha256sum` sur Linux. Isoler le réseau. Exécuter séparément
   les deux commandes de [rejeu et de corpus](README.md) pour l'hôte.
3. Consigner sorties standards et d'erreur, statuts des deux processus et
   identités des entrées. La ligne du contrôle doit être exactement celle
   attendue. Le corpus vérifie les sorties de 16 processus, dont un sujet
   modifié, MAX-2 omise, des règles bien formées mais logiquement incorrectes,
   un trou, une tentative d'axiome et un succès de solveur sans terme.
4. Renvoyer le même certificat de Linux vers Windows et le rejouer dans une
   copie propre du contrôleur de confiance. Comparer les deux sens, pas seulement
   le nombre de succès. Une différence d'entrées rend les résultats non
   comparables ; une différence de verdict à entrées égales bloque J1a.
5. Faire consigner par le relecteur la référence qu'il a approuvée, les
   dépendances et les réserves. Une remise d'un paquet candidat ou un accord
   du noyau ne vaut pas signature humaine.

## Essai de compatibilité du 21 décembre 2026

Ubuntu 26.04.1 LTS x86-64, WSL 2 (3.0.5.0), noyau
`6.18.58.1-microsoft-standard-WSL2`. Lean 4.37.1 pour Linux a été installé
dans `~/.pendula-tools/lean-4.37.1-linux` après contrôle du SHA-256 de
l'archive. Pour le retrouver dans un terminal Ubuntu, utiliser
`export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"` puis les
commandes Linux du [guide](README.md). Le profil du terminal n'a pas été modifié.

Les quatre entrées de la table ci-dessus ont été copiées à l'identique dans
un répertoire privé du système de fichiers Linux. Le rejeu et le corpus y
ont tourné dans des espaces réseau isolés avec `unshare --user --map-current-user --net`.
Le certificat rapatrié avait la même empreinte et a été rejoué sous Windows
dans une copie propre. L'isolement réseau de Windows n'a pas été établi.

| Observation | Ubuntu sous WSL 2 | Windows x64 |
|---|---|---|
| Rejeu K/1 `max-i32` | MAX-1 et MAX-2 acceptées, `axioms=#[]` | Même verdict au retour |
| Corpus | 16 résultats attendus | 16 résultats identiques, dans le même ordre |
| Statuts du rejeu et du corpus | 0 et 0, erreurs standard vides | 0 et 0, erreurs standard vides |

Les deux verdicts indiquent `publication=NO`. Ces observations portent sur
le programme typé fixé à la main, pas sur un compilateur ni un binaire.
WSL 2 partage l'hôte Windows. Les observations ne s'étendent pas à toutes
les installations Linux. La revue indépendante reste à documenter.

## Fiche à remplir par l'opérateur indépendant

| Élément | Windows x64 | Ubuntu x64 sous WSL 2 |
|---|---|---|
| Machine, OS, noyau, provenance de Lean | Développement local, version ci-dessus | Version WSL et archive contrôlée ci-dessus |
| Empreintes vérifiées depuis une référence externe approuvée | À confirmer | À confirmer |
| Rejeu local de développement | K/1 accepté, MAX-1 et MAX-2, liste d'axiomes vide | Même verdict |
| Corpus de développement | 16 résultats attendus observés | 16 résultats identiques |
| Rejeu hors ligne indépendant dans les deux sens et journaux | En attente | En attente |
| Budget observé, revue des licences, relecteur et autorité de poursuite | En attente | En attente |

**Limites et arrêt.** Le fichier est limité à 1 024 octets ; l'ajout de la
déclaration au noyau reçoit une limite de 1 000 000 de battements internes et
une profondeur de 512. Cela ne borne pas tout le processus. Mesurer séparément
temps mural et mémoire maximale, puis fixer les plafonds de réception avec la
qualité avant d'élargir le corpus. Aucun dépassement ne se résout en désactivant
un contrôle.

**Distribution.** Cette expérience utilise Lean séparément, sans inclure ses
binaires dans Pendula. Le cœur est sous [Apache-2.0](https://github.com/leanprover/lean4/blob/v4.37.1/LICENSE).
Les [notices des binaires](https://github.com/leanprover/lean4/blob/v4.37.1/LICENSES)
incluent notamment les exceptions LLVM et des composants sous LGPL. Avant tout
regroupement, le responsable licences doit vérifier pour chaque archive les
composants réellement livrés, notices, obligations relatives aux sources et
conditions de remplacement des bibliothèques. Pas d'avis juridique donné ici.

Les pièces encore en attente restent exigées pour une qualification officielle.
Les essais du frontal K/2 ne remplacent pas ces pièces.

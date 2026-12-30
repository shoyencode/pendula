# 4S — Fidélité de lecture de trois clauses K/2

Remise pour contre-revue du 24 décembre 2026, après l'intégration de 4L.
Expérience réalisée avec
l'assistance de GitHub Copilot, hors CLI et paquets. Seuls ce document et
[ReadingFidelity4S.lean](tools/ReadingFidelity4S.lean) sont ajoutés.

## Ce qui est établi

**Accord structurel observé.** `Snapshot.prepare` lit les trois fichiers
[Demo](examples/Demo.pdl), [Stock](examples/Stock.pdl) et
[Policy](examples/Policy.pdl), les passe au vrai `parseSource` puis à
`build`, et contrôle la fraîcheur des sources. L'expérience projette les
arbres effectivement obtenus en listes préfixes de nœuds avec arité ;
elle conserve les noms, opérateurs, annotations et l'ordre des enfants,
pas les coordonnées des jetons. Elle compare l'arbre brut et l'arbre K/2
à un attendu écrit à part, sans oracle fondé sur le rendu K/2.

| Clause | Attendu contrôlé |
|---|---|
| MAX-1 — `Demo::maximum::upper` | Première postcondition : `result >= a and result >= b`. |
| MAX-2 — `Demo::maximum::member` | Seconde postcondition : `result = a or result = b`. Aucune autre clause ni précondition ; `a`, `b` et `result` sont `I32`. |
| DOM-1 — `Stock::reserve::available` | Première précondition : `stock >= 0 and stock < Policy::Limit`, soit `0 <= stock` et `stock < Policy::Limit`. `stock` est le premier paramètre `I32` ; `Policy` est importé directement ; `Policy::Limit` est une constante `I32` déclarée et évaluée à `100`. |

Les clauses et leurs comparaisons portent l'annotation `Bool`. Pour le
corps du maximum, le contrôle structurel de [4T](NATIVE-LINUX-4T.md) est
réexécuté sans éditer son terme ni ses attendus. Il ne concerne pas le
maximum K/1 de [PROFILE.md](PROFILE.md).

**Validation par le lecteur séparé.** `Proof.Reader.validate` confronte
l'unité typée à l'arbre parsé et aux imports. Il est appelé explicitement,
sans moteur de recherche ni certificat. La valeur de `Policy::Limit`
est comparée séparément au littéral et à la valeur de `build` : la réussite
de `Reader.validate` seule ne valide pas cette valeur. Le recalcul des
constantes dans `Proof.Semantics.obligations` n'est pas exercé ici.

**Dérivation contrôlée par le noyau.** `Reads s ty raw typed` exige que
`raw` soit l'effacement des annotations de `typed` et que `Typed s ty typed`
soit dérivable. Les règles du fragment distinguent les variables locales
`I32`, les littéraux dans la plage signée, et une liaison de constante
`I32` associant un propriétaire directement importé, le nom qualifié
et une valeur dans la plage. `>=`, `<` et `=` prennent deux `I32` et
produisent un `Bool` ; `and` et `or` prennent deux `Bool`. Le fragment ne
traite pas la qualification d'un nom global non qualifié.

`upper_reading`, `member_reading` et `available_reading` dérivent les trois
formes attendues dans leurs portées respectives. Pour DOM-1, la dérivation
est paramétrée par la valeur `I32` de la liaison : la référence dans l'arbre
ne contient pas le nombre. `checkStock` vérifie donc aussi la déclaration
source, sa forme typée et la valeur de la constante dans l'unité construite.
Le raccord à l'exécution est la comparaison des projections réelles avec
les formes de ces dérivations. Lean ne démontre pas le résultat de cette
comparaison pour les fichiers lus.

## Contre-épreuves et limites

| Copie expérimentale | Observation sur `Stock::reserve::available` (DOM-1) |
|---|---|
| Retrait de `import Policy;`, sans déplacer la référence, avec `Policy.pdl` toujours présent | Le vrai `build` refuse avec `IMPORT_REQUIRED` sur la référence. Le vrai lecteur, confronté à cette source parsée et à l'arbre K/2 original, refuse au même site avec `READER_MISMATCH`. |
| `Policy::Limit` passe de `100` à `50`, avec `Stock.pdl` inchangé octet pour octet | `build` et le lecteur acceptent la variante sous sa propre identité. L'attendu `100` la refuse au contrôle de valeur ; l'attendu `50` confirme sa lecture. Les identités de l'instantané et du sujet changent, ainsi que les clés de `Policy` et de son importateur `Stock`. |
| Contrôle d'admission pour `stock=75, request=1`, sans appeler le corps | Admis avec `100` ; avec `50`, refus `PRECONDITION` attribué à `available`. Ce résultat ponctuel ne conclut pas sur la compatibilité générale. |

La variante à `50` est construite dans un répertoire temporaire supprimé
après l'essai. Les contre-épreuves DOM-1 ne modifient pas séparément
l'opérateur, l'ordre des opérandes, l'étiquette ou la nature de la clause.

**Premier maillon non démontré :** des octets `.pdl` aux arbres et aux
liaisons réellement construits. L'oracle, la projection et ses comparaisons
constituent ici un contrôle exécutable, pas un théorème reliant `parseSource`,
`build` ou `Reader.validate` à la relation. La sémantique de l'évaluateur
K/2, le contrôle des budgets et le lien au natif ne sont pas démontrés.
Les outils et l'hôte observés restent supposés corrects. Aucune conclusion
sur l'exécution ou l'unicité de la bibliothèque n'est rendue.

## Refaire sur Ubuntu x86-64 / WSL 2

Hôte observé : Ubuntu 26.04.1 LTS, WSL 2, noyau
`6.18.58.1-microsoft-standard-WSL2`. Lean 4.37.1 et Lake
`5.0.0-src+6be762c`, révision `6be762c4573d467cf3159beda61a8e74cc269a36`,
étaient déjà présents. Partir d'une archive Git locale de la candidature
(`git archive --format=tar HEAD`), extraite sur le système de fichiers
Linux dans un répertoire neuf sans `.lake`. Depuis sa racine, ouvrir un
sous-shell isolé dans lequel exécuter les commandes de rejeu, sans
installation ni élévation :

```bash
unshare --user --map-current-user --net bash
```

Dans le sous-shell :

```bash
set -euo pipefail
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
uname -srmo
lean --version
lean --githash
lake --version
lake --no-cache --rehash build +Pendula.Proof.Reader
lake --no-cache env lean -DwarningAsError=true tools/ReadingFidelity4S.lean
lake --no-cache env lean -DwarningAsError=true --run tools/ReadingFidelity4S.lean
lake --no-cache env lean -DwarningAsError=true --run tools/MaximumTransfer4T.lean
sha256sum tools/{ReadingFidelity4S,MaximumTransfer4T}.lean examples/{Demo,Stock,Policy}.pdl \
  Pendula/{Compiler,Snapshot,Proof/Reader}.lean
```

Les quatre commandes Lake ont rendu **0** sur cet hôte : construction du
lecteur, compilation 4S, exécution 4S (y compris les deux contre-épreuves)
et réexécution 4T. `#print axioms` ne rapporte **aucun axiome** pour les
trois dérivations 4S. Pour 4T, `signed_preserves` dépend toujours de
`propext`, et ses deux théorèmes de contre-épreuve n'ont aucune dépendance
axiomatique rapportée. Une liste vide ne transforme pas une dérivation
locale en certificat ni en vérification du frontal.

| Valeur de `Policy::Limit` | SHA-256 instantané | SHA-256 sujet K/2 |
|---|---|---|
| 100 | `7b235ab6f6e1b8cc4ac8b21179637f070151583c84c2eb2eedf73a562ac7bd5e` | `ac328eb0c88ecafb5b845ca0a13d8a979bb0ce0dce646fa7d4b5f8a2f4d0efe0` |
| 50 | `1a9e6203ca6be28758b35b264c8f40129b92244f30fd429d259ef81134a91883` | `4e7217e61686457fcaaaec7354863e7f873960b17af6015cd72fed0e114ad6e7` |

| Fichier dans la copie Linux | SHA-256 |
|---|---|
| `tools/ReadingFidelity4S.lean` | `4f03d1ac98eebfb168782889383af5815582a934808e8ec6be5ce9754b22eabd` |
| `tools/MaximumTransfer4T.lean` | `afad1fa79dff3a54beec55285cd365a1045b19eca0869ad186a9f81e3f524305` |
| `examples/Demo.pdl` | `ad901c14334076dde07977914e8e8fa9cff4a28ac121543dd73ec36db394398f` |
| `examples/Stock.pdl` | `ec19acfa2db3f9fe29e073be9240ec4efde81100e28279dfd524fd35c3bde390` |
| `examples/Policy.pdl` | `618ea187ef5d2a88c630b63477cab2a62ee066f2e0e93e4bc7e24d8ac13b7129` |
| `Pendula/Compiler.lean` | `dddc0ec0ba6292e6c8b1e4702c86cd110c5b299bf55c95e58c722b4a6994e25c` |
| `Pendula/Snapshot.lean` | `b742d59fe7c6f4965c09bbc549020eae24ddcff66edb32bf4e1922100e556e8b` |
| `Pendula/Proof/Reader.lean` | `ffcdd067bdb87409e8af7c4e984fabddd23ffdacd2dd6531a95412c0545dea5a` |

Ces empreintes sont des repères locaux, pas une référence externe ni une
signature. Aucun `.pcert` n'a été produit ou rejoué, aucun contrôle OpenSSH
ni essai Windows ou Linux natif n'a été effectué. Pas de qualification J1, de
réception R6, de bilan J4 final ni de publication. Arrêt pour contre-revue.

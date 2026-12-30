# 3D — Sorties et sites du pilote Linux

Compte rendu de la contre-revue interne du 24 décembre 2026.
L'historique Git et les pièces de la campagne ne sont pas inclus
dans la copie de transfert.

## Frontière du lanceur

Le format privé de [3A](NATIVE-LINUX.md) ne change pas : statut **0** pour
une valeur ou un refus métier `error(Limit)` sans charge, **1** pour un
diagnostic traité. Ces deux statuts supposent que le lanceur a écrit et
vidé stdout sans erreur. Au démarrage, le lanceur ignore `SIGPIPE` dans
son seul processus : un tube sans lecteur fait remonter `EPIPE` à
`puts`, `printf` ou `fflush`, quelle que soit la disposition héritée.
Comme pour `/dev/full` (`ENOSPC`), le lanceur tente d'écrire
`pilot: stdout` sur stderr et retourne **2**, sans observation exploitable.
Si l'établissement de la disposition échoue, il tente `pilot: SIGPIPE`
sur stderr et retourne également **2**. La livraison de stderr n'est pas
garantie et d'éventuels octets partiels de stdout ne valent pas résultat.

V6 classe un retour normal **2** comme `incompatible-status` avant
d'interpréter les octets. Il continue à distinguer un processus terminé
par signal (`signal`), une sortie sans LF (`truncated-output`), une
collecte incomplète (`collection-failed`) et un échec de démarrage
(`launch-failed`, `errno` disponible, sans déduire une cause du chargeur).
Le nouveau cas V6 simule un `EIO` à la lecture des attributs de stderr :
l'ELF de test a terminé à **0**, avec un JSON complet sur stdout, mais
aucune observation n'est admise.

## Rejeu et résultats

Ubuntu 26.04.1 LTS x86-64/WSL 2, noyau `6.18.58.1-microsoft-standard-WSL2`,
ext4, UID 1000. Chaîne préexistante : Lean 4.37.1
(`6be762c4573d467cf3159beda61a8e74cc269a36`), Lake `5.0.0-src+6be762c`,
GCC 15.2.0, GNU binutils 2.46, glibc 2.43 et Python 3.14.4.
Copies propres extraites de `git archive --format=tar` sur le système de
fichiers Linux, sans objets Lake transférés. Depuis la copie candidate :

```sh
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
export LC_ALL=C
lake --no-cache --rehash build Pendula
python3 tools/test-pilot-maximum.py pilot-evidence
python3 tools/test-pilot-observation.py observation-evidence
python3 tools/test-pilot-runtime.py runtime-evidence
for test in TestCompiler TestDiagnostics TestProof TestRecords TestTableScaffold TestTables TestTransitions; do
  lake --no-cache env lean -DwarningAsError=true --run "$test.lean"
done
```

Les onze commandes ont rendu **0**, stderr vide. Le corpus existant
conserve ses **31 attendus** : 15 valeurs et 1 refus métier au statut 0,
12 diagnostics au statut 1 concordants entre K/2 et ELF, et 3 refus
d'émission au statut 1. Les **29 essais V6 d'origine** sont inchangés :
4 observations admises, 20 rejets de sortie/format/statut, un signal
(`−15`), un délai (enfant récolté à `−9`) et 3 non-lancements.
Delta : **1** `collection-failed` simulé dans V6, **4** échecs d'écriture
du vrai ELF et **8** comparaisons de sites.

Sur l'ELF bénin `Demo::maximum(2, 3)` du mandat, le tube sans lecteur
donnait `−13` (`SIGPIPE`) avec la disposition par défaut et **2** si
héritée ignorée ; `/dev/full` donnait déjà **2**. Sur le candidat, les
deux modes du tube et les redirections vers `/dev/full` d'une valeur
`maximum(2, 3)` et d'un diagnostic `ARITY` (`maximum` lancé avec `2`
seul) donnent tous **2**, avec `pilot: stdout` sur stderr. Les essais
redirigent stdout vers le canal réel, pas vers une capture ordinaire.

L'ELF de `Precise::incrementOrKeep` a été reconstruit deux fois depuis le
même chemin logique `runtime-evidence/sites.pdl`, une fois en LF et
une fois en CRLF, sans autre différence d'octets. Pour chaque entrée et
chaque version, l'ELF, `UnitK.run` et l'attendu littéral concordent sur
le statut **1** et les champs `tag`, `owner`, `clause`, `file`, `line`
et `column` :

| Entrée | Diagnostic et propriétaire | Clause | Site du token |
|---|---|---|---|
| `-1` | `PRECONDITION`, `Precise::incrementOrKeep` | `nonNegative` | 12:12, étiquette de la première faute |
| `0` | `PRECONDITION`, `Precise::successor` | `positive` | 17:8, appel dans `case successor(n)` |
| `1` | `POSTCONDITION`, `Precise::successor` | `next` | 6:11, étiquette de clause |
| `2147483647` | `POSTCONDITION`, `Precise::successor` | `atLimit` | 5:11, étiquette de clause |

## Pièces locales et limites

Chemins relatifs à la racine de la campagne :

| Pièce | SHA-256 |
|---|---|
| `candidate.tar` | `b08c9e0fce6612ba4f69a00161304ea65bf2d0b1db79aff78daa27e9ae0bd6dd` |
| `evidence/SHA256SUMS` (440 entrées revérifiées) | `6e75965a38f79cc677e445a417e3a8e4c9a1223876071520ef175ac6ceecaa70` |
| `candidate/runtime-evidence/sites-lf.pdl` | `9fc8910f7e5d4b3e79b9014e2e24c9970c99f5fa60fdb06a0ac6d10de3e798c5` |
| `candidate/runtime-evidence/sites-crlf.pdl` | `097231b7196d5b99e264a9295138dd7b322709b5fd3389c8383d510787912d92` |
| `candidate/runtime-evidence/runtime-demo.elf` | `6feed5ee6e77a80dc936a00dfdf88cc3dcaa1148dcd75f2b6222c39d16b5ef1d` |

`evidence/commands.tsv` et `host.txt` consignent commandes, statuts et
hôte. Sous `candidate/`, les trois dossiers `*-evidence` conservent les
journaux JSONL et les flux bruts disponibles ; `runtime-evidence` conserve
les deux sources, leurs identités (`sources.jsonl`) et les redirections
hors capture (`transport.jsonl`). La sonde est consignée dans
`probes.stdout` (SHA-256
`73a5e1be584a330cc58c44737a1f164f5c76852f04f89b9c9829746f09e5f735`).

Pas de carte de débogage : les positions viennent des tokens K/2 de la
source à l'émission, pas de l'ELF ou d'une relecture d'un fichier courant.
Les empreintes n'attestent ni l'image chargée ni ses dépendances.
Les écritures courtes et l'absence réelle d'une dépendance n'ont pas été
exercées. Aucun essai hors Linux, réseau, installation, élévation ou
changement de protections. Les régressions K/2 ne sont ni une nouvelle
preuve des témoins, ni un contrôle OpenSSH des références, ni une preuve
machine. Aucune conclusion J3, fusion ou publication.

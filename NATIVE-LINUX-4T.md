# 4T — Inverser la branche du maximum signé

Expérience locale de recherche, hors CLI, pilote et paquets. Le sujet est
`Demo::maximum` dans [Demo.pdl](examples/Demo.pdl), construit en K/2.
Ce n'est pas le maximum K/1 fixé à la main dans [PROFILE.md](PROFILE.md).

## Ce que le noyau vérifie

Dans [MaximumTransfer4T.lean](tools/MaximumTransfer4T.lean), deux entrées
`I32` sont des entiers compris entre `-2147483648` et `2147483647`, bornes
incluses. Un bloc compare les deux entrées puis sélectionne l'un de deux
retours, chacun projetant `a` ou `b`. L'expérience remplace
`if a >= b then a else b` par `if a < b then b else a`, en ordre signé.

`select_preserved` sépare `a < b` de `b <= a`, égalité comprise : les
gardes prennent des chemins opposés, mais ces chemins sélectionnent la
même entrée. `before_contract` établit les deux garanties sur ce résultat :
MAX-1 / `upper` exige `r >= a` **et** `r >= b`, MAX-2 / `member` exige
`r = a` **ou** `r = b`. Le modèle vérifie les clauses dans cet ordre et
distingue leurs refus d'un retour normal. `signed_preserves` compose ces
faits sur **toutes** les paires I32 : les deux blocs retournent normalement
la même valeur et cette valeur satisfait les deux clauses.

Lean rapporte `propext` pour la preuve signée (les lemmes d'ordre sur
`Int` de cette version, dont `Int.le_refl`, en dépendent). C'est
l'extensionalité propositionnelle de Lean, pas une hypothèse sur
Pendula. Les deux théorèmes de la contre-épreuve n'ont aucune dépendance
axiomatique rapportée. Le profil K/1 de [PROFILE.md](PROFILE.md) refuse
`propext`, et les certificats [K/2](PROOF.md) exigent une liste d'axiomes
vide. La preuve signée de cette expérience n'est admissible par aucun de
ces deux contrôleurs et ne modifie pas leurs règles.

`unsignedAfter` ne change que l'ordre de la garde de destination. Pour
interpréter les mêmes bits comme non signés, le modèle ajoute `2^32` si la
valeur signée est négative. Sur `(-1, 2)`, `4294967295 < 2` est faux et le
bloc sélectionne `-1`, au lieu de `2`. MAX-2 reste vraie, mais MAX-1 est
fausse et le modèle refuse le retour avec `rejectedUpper`.
`unsigned_does_not_preserve` réfute le **même** prédicat `Preserves` que
celui démontré pour la variante signée. « Signé » désigne ici l'ordre
numérique et non une signature de fichier.

## Raccord au témoin K/2

L'exécutable lit `examples/Demo.pdl`, appelle `parseSource` puis `build`,
et exige une déclaration unique nommée `Demo::maximum`, non constante,
de signature `(a : I32, b : I32) -> I32` dans cet ordre. Il contrôle
structurellement le corps et les expressions des deux clauses, nœuds,
annotations de type, opérateurs, références et ordre des enfants compris.
Il exige exactement les deux postconditions `upper` puis `member`, sans
précondition. Les coordonnées des tokens ne font pas partie de cette
identité logique. Les mutations du corps, des paramètres ou de l'une des
clauses sont parsées et typées en mémoire puis refusées à la frontière
correspondante, sans écrire les témoins.

Ce raccord est **un contrôle de forme**, pas un théorème de simulation
de l'évaluateur K/2. Quatre essais de `UnitK.run` sur le témoin inchangé
comparent les valeurs à celles des deux blocs et à des attendus littéraux.
Sur `(-1, 2)`, `UnitK.checkPost` confirme séparément que la valeur
candidate `-1` est refusée par `Demo::maximum::upper` ; ce n'est pas
l'exécution d'un corps K/2 non signé.

**Premier maillon manquant :** démontrer que l'évaluateur K/2, sur cet
arbre reconnu, associe à toute paire I32 admise le même retour normal et
les mêmes évaluations de clauses que le bloc source. `evaluate` et
`invoke` sont `partial` dans [Eval.lean](Pendula/Eval.lean) ; leurs
équations ne sont pas déroulées ici par le noyau. Les exemples exécutés
ne déchargent pas cette obligation, qui n'est pas posée en axiome.

Le bloc transformé n'est ni construit en K/2, ni produit par le
compilateur, ni injecté dans le pilote. Les quatre refus ne testent
pas séparément une garde différente, un ordre de clauses inversé ou
une précondition ajoutée. Le filtre historique de `Demo::maximum` n'admet d'ailleurs
pas `<` : voir [NATIVE-LINUX.md](NATIVE-LINUX.md). Cette preuve ne couvre
ni le compilateur, ni les budgets des appels complets, ni le C ou l'ELF,
ni l'ABI, les appels ou le chargeur. Elle ne modifie ni règles de preuve,
ni certificats, ni verdicts, et n'ouvre pas 4L.

## Refaire l'expérience sur Ubuntu x86-64 / WSL 2

Dans une copie Git propre de la candidature sur le système de fichiers
Linux, sans `.lake` préexistant, utiliser la chaîne déjà présente. Exécuter
les commandes dans un espace réseau isolé sans élévation :

```bash
unshare --user --map-current-user --net bash
set -euo pipefail
export PATH="$HOME/.pendula-tools/lean-4.37.1-linux/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
lean --version
lean --githash
lake --no-cache --rehash build +Pendula.Eval
lake --no-cache env lean -DwarningAsError=true tools/MaximumTransfer4T.lean
lake --no-cache env lean -DwarningAsError=true --run tools/MaximumTransfer4T.lean
```

Le premier appel à `lean` via Lake vérifie les termes et rapporte leurs
dépendances axiomatiques ; le second répète ce contrôle et exécute les contrôles de forme, les
quatre comparaisons de valeurs et la contre-épreuve. Un écart rend le
processus non nul. Ces observations locales ne sont ni un rejeu de
certificat ni une réception. Arrêt pour contre-revue 4T.

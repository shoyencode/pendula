# Pendula 1F : lire un verdict et comparer deux versions

**Un contrôle, deux niveaux de détail, deux formats.** L'affichage ne modifie
ni le certificat ni les règles. Les messages et pistes de correction sont
déterministes. Aucune connexion ni IA n'est requise. Une IA peut expliquer
une erreur ou proposer une modification ; elle ne peut ni valider une preuve
ni approuver les nouvelles règles.

## Vérifier une bibliothèque

Après la [construction locale](README.md), remplacer `pendula` par
`lake env lean --run Main.lean` sous Windows, ou par `.lake/build/bin/pendula`
sous Ubuntu. Pour le lecteur indépendant, remplacer **`pendula verify`**
par `lake env lean --run Verify.lean`. Utiliser une installation de confiance.

```text
pendula verify SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR
pendula verify --verbose SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR
pendula verify --format json SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR
pendula verify --verbose --format json --lang en SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR
```

`--lang fr` et `--format text` sont les valeurs par défaut. Les options se
placent après la commande, avant le séparateur `--` des arguments de `run`.
`prove` accepte les mêmes options mais exige les trois chemins, dont un
**nouveau** fichier de sortie.

### Sélection explicite sans arguments

Pour pouvoir taper `pendula verify`, créer `pendula.verify.json` dans le
répertoire courant du contrôleur. Exemple pour une copie inchangée du paquet
initial du lot 1E :

```json
{
  "snapshot": "7b235ab6f6e1b8cc4ac8b21179637f070151583c84c2eb2eedf73a562ac7bd5e.pds",
  "certificate": "original-ubuntu.pcert",
  "sources": "examples"
}
```

Utiliser les noms réellement produits par `snapshot` et `prove`. Les trois
chemins sont relatifs au répertoire courant, sans remontée `..`. Aucun autre
champ, aucune commande, aucun chemin vers un noyau ou une autorité. Les trois
arguments explicites **remplacent** cette sélection ; une liste partielle est
refusée. Il n'y a ni recherche dans les parents ni choix du fichier le plus
récent. Le sélecteur est relu avant l'affichage du résultat. Il ne constitue
pas une approbation. Le conserver hors du dossier plat des sources `.pdl`.

```text
pendula verify
pendula verify --verbose
pendula verify --format json
pendula verify --verbose --format json
```

### Exemple : comprendre `P1001`

Dans [Demo](examples/Demo.pdl), `incrementOrKeep` satisfait `monotone`.
Pour `n = 0`, les réponses 0 et 1 sont pourtant toutes les deux permises.
Le diagnostic souligne le nom de la clause, donne les valeurs et suggère
de préciser les cas. **Ce n'est pas une violation de `monotone`.** C'est
l'exigence supplémentaire d'un résultat unique qui échoue. Comparer avec
[Precise](examples-precise/Precise.pdl), sans modifier l'oracle initial.

Le détail expert montre le corps typé, les préconditions, postconditions,
constantes et imports résolus. Les variables naturelles `v0`, `v1`, etc.
encodent les paramètres puis deux blocs de résultats candidats. Les champs
imbriqués sont nommés par leur chemin (`s.lecture.valeur`), suivis de
l'étiquette si le retour est un `Result`. La définition de chaque `gN` est
locale à son obligation : une sous-expression commune n'est imprimée qu'une
fois. `exists` demande un témoin ; `forall … not` exclut tous les
contre-exemples. Les hypothèses de confiance sont distinctes des axiomes.
Voir [la portée exacte des théorèmes](PROOF.md).

## Rapports pour les agents et les outils

`--format json` écrit **un objet JSON** sur la sortie standard, y compris
en cas d'erreur traitée. [Schémas 1.0 à 1.3](diagnostics.schema.json), JSON Schema
2020-12. Ne jamais déterminer le résultat en analysant une phrase traduite.

- Pour les sorties scalaires, `--format json` sélectionne 1.2 ; ajouter
  `--schema-version 1.0` pour retrouver la forme historique. Le texte reste
  le format par défaut. Le sélecteur concerne seulement l'enveloppe
  scalaire ; les rapports structurés gardent automatiquement 1.1 ou 1.3.
  La provenance 1.2 est déclarative : une information indisponible vaut
  `null`, tous les états de vérification valent `UNKNOWN`. Le rapport
  n'atteste ni le paquet, ni le lecteur, ni les objets chargés.
- Pour une comparaison 1.2, `functions[].sourceVersion` indique le côté
  de synthèse et `prerequisites` donne les trois états de chaque côté
  (ou `null` pour une comparaison structurelle). Le texte les présente
  aussi. Les obligations d'unicité ne sont pas des prérequis et la
  couverture ne compte pas les deux côtés.
- Le format 1.1 étend les rapports de preuve ou de comparaison impliquant
  un enregistrement avec `records` et `baselineRecords` (nul hors comparaison).
  Les champs sont listés dans l'ordre déclaré. Une valeur composée, y compris
  dans `observedResult` ou un témoin, a la forme
  `{"kind":"record","type":"Mesures::Lecture","fields":{"valeur":7,"valide":true}}`.
  Les valeurs imbriquées suivent la même règle. Les sorties simples de
  `run` restent du texte dans `result`.
- **Profil 2E actif :** une bibliothèque reconstruite
  contenant au moins une déclaration de table, même importée ou inutilisée,
  sélectionne le JSON 1.3, la capture `2E.1` et le certificat `2.3`.
  Le JSON fournit `tables`, par exemple
  `[{"name":"Temoin::T","capacity":2,"payload":"Temoin::Paire"}]`.
  Une valeur est
  `{"kind":"table","type":"Temoin::T","entries":[{"key":-1,"quantite":0,"titulaire":0}]}` ;
  une table vide a `entries:[]`. `run` rend aussi ses résultats structurés
  dans `result`, y compris `ok` et `error` ; les témoins et candidats de
  diagnostic emploient la même représentation. `functions[].slots` donne
  la largeur totale ; ce champ n'est pas ajouté aux autres rapports.
  Les entrées sont ordonnées
  par clé signée, distinctes et limitées à deux ; le schéma contrôle la forme
  et les bornes, pas l'ordre ni l'unicité des clés. Il ne valide pas un
  certificat ni les invariants de son vecteur de naturels.
- Le choix de profil dépend des sources reconstruites, pas d'un certificat
  fourni. Une erreur antérieure à l'identification du profil garde l'enveloppe
  générique. Après réouverture d'une capture tabulaire, `prove` conserve
  l'enveloppe 1.3, `tables` et `snapshotProfile` en cas d'échec de fraîcheur,
  de recherche, de contrôle de taille, d'écriture ou de rejeu final.
  `SYMBOLIC_LIMIT` donne le code 2 et la raison `SYMBOLIC_LIMIT`, sans
  écrire de certificat. Les formats historiques ne changent pas. `diff` et `mutations` impliquant une
  table sont refusés explicitement avec le code 2, sans verdict de comparaison.
  Une limite de preuve, notamment au-delà de 32 emplacements, est
  indéterminée ; à 32, le passage du filtre ne garantit pas la fermeture.
  `reference` et `check` refusent les bibliothèques à tables : le format
  d'approbation ne lie pas encore leurs déclarations. `check` relit et
  reconstruit la capture avant tout accès à l'autorité. Si la capture et
  l'autorité sont toutes deux indisponibles ou invalides, l'erreur de capture
  précède donc l'erreur d'autorité, même pour le chemin historique.
  Ce refus ne constitue
  ni une preuve ni une approbation.
- `command`, `status`, `exitCode`, `host`, `target`, `publication` identifient
  l'opération. Pour `verify` et `prove` : 0 `PROVED`, 1 `REFUTED`, 2
  `INDETERMINATE`, 3 `CERT_REJECTED`. Un certificat rejeté ne réfute pas
  le programme. Une simple commande de compilation ou d'évaluation ne donne
  jamais `PROVED`. Pour `run`, `EVAL_LIMIT` est `INDETERMINATE` (code 2)
  avec une bibliothèque à tables et reste `ERROR` (code 1) sur le chemin
  historique.
- Les rapports contrôlés précisent `scope`, `snapshot`, `subject`, `profile`,
  `compilation`, `tests`, `approval`, `functions` et `coverage`. La couverture
  sépare présence de clauses, domaine, exécution, définition et unicité. Ne
  pas additionner des catégories qui se recouvrent. `tests=NOT_RUN` est
  normal pour le rejeu d'une preuve : ce n'est pas un lancement de tests.
- `diagnostics` contient les codes, la catégorie, la gravité, `function`
  (racine), `owner` (déclaration concernée), `clause`, les autres étiquettes
  pertinentes, la localisation, la raison, le témoin et la suggestion. Pour
  un appel, distinguer le site de la faute de la déclaration de la clause.
  Si une postcondition échoue, `observedResult` indique la valeur calculée
  par `owner`. Elle est distincte des réponses permises par le contrat.
  Si plusieurs clauses interviennent, `clause` peut être nul : consulter
  `clauses` plutôt que désigner arbitrairement une clause fautive.
- `counterexample` est nul sans témoin. Les valeurs numériques et booléennes
  restent typées. Les issues métier ont les formes `{"kind":"ok","value":7}`
  ou `{"kind":"error","reason":"Insufficient"}`. `allowedResults` n'est pas
  ordonné par préférence ; `candidate`, `before` et `after` ne sont renseignés
  que lorsqu'ils s'appliquent.
- `--verbose` ajoute les obligations quantifiées, les variables, `assumptions`,
  `axioms`, `budgets`, la version de Lean et le profil de capture. La mention
  `proof=none` de **`snapshotProfile`** décrit la capture avant preuve, pas la
  décision de `verify`.

Les crochets sont désormais reconnus par le lexeur. Dans une source
historique déjà invalide, un crochet isolé peut donc donner `SYNTAX` plutôt
que `LEX_CHAR` (même code `P1505`).

**Intégration éditeur et MCP.** Les lignes et colonnes commencent à 1, la fin
est exclusive, une colonne compte un caractère Unicode. Avec le texte gelé,
les offsets `rawByteStart/End` et `normalizedByteStart/End` comptent les octets
UTF-8 depuis 0, avant et après normalisation CRLF → LF. Pour LSP, convertir
dans l'encodage de positions négocié, après avoir vérifié l'identité du
document. Pour un lecteur MCP, n'exposer que des rapports déjà produits, en
lecture seule, sans ouvrir les chemins contenus dans les diagnostics. Les
serveurs eux-mêmes sont hors lot.

| Codes | Interprétation |
|---|---|
| P1001–P1006 | Résultat non unique, domaine vide, contradiction, absence d'issue ou pré/postcondition indéfinie. |
| P1101–P1103 | Appel hors précondition, garantie violée, calcul I32 hors plage. |
| P1201–P1204 | Obligation ouverte ou limite, désaccord du rejeu, certificat invalide, chaîne introuvable. |
| P1301–P1303 | Sujet périmé, paquet divergent ou approbation indisponible. |
| P1401–P1402 | Sélection de fichiers ou arguments invalides. |
| P1501–P1506 | Typage, déclarations, résolution, motifs, source ou module manquant. |
| P1601–P1607 | Type inconnu, enregistrement vide, champ dupliqué, absent ou inconnu, projection invalide ou schéma trop grand. |
| P1900 | Erreur technique sans diagnostic plus spécifique. |
| P2001–P2006 | Domaine réduit, garantie affaiblie, changement d'interface, prérequis incomplets, différence inverse ou changement de comportement. |

Un agent doit vérifier la version, le statut du processus et celui du
document, la commande, les identités et la portée. Un flux absent, tronqué,
incompatible ou périmé ne permet jamais d'annoncer un succès. Ni le JSON
ni une explication générée ne se substituent à un `.pcert`.

## Comparer deux versions et étudier une mutation

```text
pendula diff OLD.pds NEW.pds --verbose
pendula mutations OLD.pds MUTANT_DIR --format json
```

`compare` reste réservé à la fraîcheur d'un paquet par rapport aux sources.
`diff` compare deux instantanés fermés. `mutations` examine **une variation
fournie** dans un répertoire `.pdl` séparé, sans écrire dans la référence.
Les deux commandes recalculent les obligations et contrôlent leurs
justifications en mémoire. Elles ne produisent ni approbation ni certificat
de distribution.

Pour chaque fonction de la référence, le nom qualifié, les noms et types
des paramètres et le type de retour doivent correspondre. Un retrait ou un
changement de signature est signalé séparément. Les ajouts, imports, constantes,
valeurs et clauses modifiés apparaissent dans `changes`. `sourceVersion`
précise de quel côté lire une position.

Une modification du schéma d'un type apparaît comme un changement `record`.
Un changement de disposition même imbriqué casse la signature concernée :
les emplacements des deux versions ne sont plus assimilables. Les comparaisons
avec enregistrements portent le profil `K/2:pure-total-comparison/2`.

**Prérequis de comparaison (correction 1G-A01).** Pour chaque fonction pure
de même signature, `diff` et `mutations` vérifient des deux côtés : domaine
habité, exécution totale et postconditions définies. L'unicité du résultat
n'est pas un prérequis de comparaison. Une réfutation contrôlée l'emporte
sur une question ouverte, quel que soit le côté. Sans réfutation, une
limite ou une justification manquante donne `INDETERMINATE` (code 2).

Par exemple, si la référence dépasse la limite de branches et que la
nouvelle fonction rend 1 au lieu du 0 promis, les deux commandes renvoient
`REFUTED` (code 1), `PREREQUISITE_REFUTED`. Le rapport conserve `P1201`
avec `BRANCH_LIMIT` côté `baseline` et `P1102` avec le témoin côté `current`.
Il réfute un prérequis, **pas la compatibilité des contrats**. La fonction
est comptée une seule fois : ses clauses et obligations sont celles du côté
décisif (la référence à égalité). Chaque diagnostic porte sa propre version,
« Version de référence » ou « Version proposée » en mode texte.

Lorsque les prérequis sont établis, pour les domaines `P` et garanties
`Q` de l'ancienne et de la nouvelle version :

| Obligation | Contre-exemple recherché |
|---|---|
| COMP-1 | Un appel admis avant, mais plus maintenant. Réduire la borne 100 à 50 exclut notamment 75. |
| COMP-2 | Une entrée anciennement admise et une réponse autorisée par la nouvelle garantie, mais interdite par l'ancienne. |

`diff` établit la préservation dans le sens ancien → nouveau. Un contrat faible
peut être préservé : ce résultat **ne signifie pas** qu'il satisfait le profil
strict. Il ne couvre ni ABI, ni reprise automatique des preuves clientes, ni
usages arbitraires de constantes publiques. Les fonctions ajoutées ne sont
pas dans le dénominateur `baseline-functions`.

`mutations` ajoute les implications inverses et une comparaison des résultats
sur le domaine commun. `EQUIVALENT` exige les cinq contrôles. Une différence
de contrat (`CONTRACT_BREAKING` ou `CONTRACT_CHANGED`) est distincte d'une
variation de corps autorisée (`DIFFERENT_ALLOWED`) ou exclue
(`DIFFERENT_EXCLUDED`). Les autres cas sont signalés séparément : signature
incomparable, prérequis réfuté, `COMPILE_ERROR`, `PROOF_NOT_FOUND` ou `LIMIT`.
Une limite ou une erreur de construction n'est jamais une preuve de différence.
Une comparaison en cours peut distinguer `ELIMINATION_LIMIT` (budget du
calcul de bornes) de `NO_DERIVATION` (pas de justification). Le rejeu seul
ne relance pas la recherche : face à un but ouvert, il signale les limites
reconstructibles ou l'absence de justification, sans deviner pourquoi le
producteur s'est arrêté.
Les codes 0, 1, 2 et 3 se rapportent au contrôle **demandé** : préservation
pour `diff`, équivalence pour `mutations`. Aucun taux de correction n'en est déduit.

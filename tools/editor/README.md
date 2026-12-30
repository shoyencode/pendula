# 5A — navigation locale expérimentale

Ce dossier contient un serveur LSP Python 3 standard sur stdio et un adaptateur
VS Code sans dépendance téléchargée. Il lit un rapport `verify` et une capture
`.pds` **choisis explicitement** ; il ne lance ni Lean, ni `verify`, ni preuve,
ne modifie pas les sources et n'effectue aucune requête réseau.

## Utilisation

Sur un hôte d'extension Linux x86-64, ouvrir exactement un dossier local
contenant le rapport, la capture et le dossier plat de sources. Avec un hôte
VS Code Linux déjà disponible, ouvrir ce dossier dans une instance de
développement de l'extension située ici :

```sh
code --extensionDevelopmentPath=/chemin/vers/Pendula/tools/editor /chemin/vers/espace
```

Cette commande suppose un véritable hôte d'extension Linux ; le shim Windows
de `code` ne démontre pas sa disponibilité. Aucune installation ni
publication n'est nécessaire ou prévue par ce dossier.

Exécuter **Pendula: charger un rapport verify local**, puis choisir le JSON,
le `.pds` et le dossier de sources. Les trois sélections doivent être sous
la racine ouverte. Les diagnostics situés apparaissent dans **Problèmes** ;
survoler le nom d'une clause pour consulter les obligations de sa fonction,
et, lorsqu'un diagnostic relie explicitement cette clause à une obligation,
son état et son témoin. Les obligations listées pour une fonction ne sont pas
attribuées automatiquement à chacune de ses clauses. Un site absent ne reçoit
pas de position inventée. Un rapport `--verbose` ajoute les énoncés.

Les profils JSON pris en charge sont **1.0, 1.1, 1.2 et 1.3**, avec les profils de
preuve et de capture de cette révision et Lean 4.37.1. En 1.2, les champs
de provenance restent des déclarations, pas une attestation.
Le rapport doit indiquer `verify`, `library`, une identité de sujet, un code
cohérent avec son état et une capture dont le nom et les octets correspondent
à `snapshot`. La forme des champs utilisés est contrôlée, sans prétendre
implémenter intégralement JSON Schema. Le résumé doit aussi concorder avec
les statuts des fonctions et des diagnostics ; une fonction `PROVED` doit
indiquer les quatre obligations du profil strict comme établies.

La capture lie localement les octets de chaque entrée : inventaire fermé,
imports inclus, fichiers et tampons ouverts comparés sans conversion des fins
de ligne. Un changement, une disparition ou une lecture impossible retire les
diagnostics et impose une nouvelle sélection après régénération de la capture
et du rapport. Les notifications de l'éditeur et une vérification périodique
de 500 ms déclenchent ce retrait ; ce mécanisme n'est pas une transaction
atomique contre une modification concurrente. Liens symboliques et fichiers
à plusieurs liens sont refusés ; accès bornés à la racine ouverte. Taille
maximale de chaque fichier : 8 Mio ; 256 sources et 256 tampons suivis au plus.
Lors d'un remplacement explicite, les anciens diagnostics sont retirés sans
avertissement de péremption si la nouvelle sélection est fraîche.

**Limite de confiance :** le statut et le code affichés sont ceux du JSON,
pas le statut d'un processus observé par l'extension. La présence d'un sujet
ne démontre pas qu'il a été recalculé depuis la capture ; un rapport fabriqué
mais structurellement plausible ne peut pas être authentifié ici. La
concordance locale ne constitue ni une preuve, ni une approbation, ni une
attestation. `REFUTED` et `INDETERMINATE` restent tels quels. L'hôte affiché
est celui déclaré dans le rapport.

## Essais Linux

Les tests prennent en entrée les données locales J5 existantes, sans les
modifier. La seconde variable désigne les rapports 1.1/1.3 produits dans
une copie Linux propre ; leur dossier parent contient les sources associées.

```sh
PENDULA_5A_FIXTURES=/chemin/vers/pendula-j5-reference \
PENDULA_5A_ADDITIONAL=/chemin/vers/evidence-records-tables \
python3 tools/editor/test_editor.py
```

Sans ces données, les tests correspondants sont signalés comme ignorés.
Les cas Unicode hors BMP et CRLF incluent une fixture synthétique distincte
des rapports produits par le projet.

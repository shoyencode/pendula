# Contribuer à Pendula

Le travail se fait dans Git local, sans diffusion. Le mandat couvre le
[profil du maximum](PROFILE.md), son [rejeu J1a](QUALIFICATION.md), le
[frontal 1C](LANGUAGE.md), [l'intégrité 1D](INTEGRITY.md) et la
[preuve locale 1E](PROOF.md), les [diagnostics et comparaisons 1F](DIAGNOSTICS.md)
la [distribution locale 1G](DISTRIBUTION.md) et les enregistrements de 2A.
Une branche et une copie de travail par intervenant. Ne pas modifier les
oracles ni les pièces de 1G-A01 pour accommoder une nouvelle fonctionnalité.
Pour le frontal, construire avec Lake
et exécuter `lake env lean -DwarningAsError=true --run TestCompiler.lean`
sur Windows et Ubuntu sous WSL 2, dans deux répertoires de construction
distincts. Comparer les rendus K/2 à sources identiques. Ne pas modifier
le certificat K/1 pour adapter un résultat du frontal.

Pour les instantanés, exécuter `lake env lean -DwarningAsError=true --run TestIntegrity.lean`.
Les signatures de test sont créées sous un répertoire temporaire, jamais
dans l'autorité réelle. Réviser l'identifiant du frontal dans `Snapshot.profile`
en cas de changement des règles ou du rendu canonique. Ne pas renouveler la
référence approuvée depuis les sources candidates.

Pour les preuves, exécuter `lake env lean -DwarningAsError=true --run TestProof.lean`
sur les deux hôtes. Vérifier aussi le rejeu de l'autre hôte avec `Verify.lean`,
qui ne doit pas importer `Search`. Une règle du modèle ou du calcul de preuve
qui change demande une revue et une nouvelle version de `formatVersion`.
Ne pas affaiblir les obligations, ajouter un axiome ou remplacer un exemple
de refus pour obtenir un succès.

Pour 1F, reconstruire avec `lake --rehash build Pendula` puis lancer
`lake env lean -DwarningAsError=true --run TestDiagnostics.lean`. Vérifier la
parité des faits, positions, codes et statuts dans les deux langues et niveaux.
Un changement incompatible du [schéma](diagnostics.schema.json) demande une
nouvelle version. La traduction ne doit jamais être relue pour comparer deux
fautes ou décider de la réussite d'une preuve.

Pour 2A, lancer `lake --no-cache env lean -DwarningAsError=true --run TestRecords.lean`.
Rejouer aussi les témoins scalaires de 1G-A01 sans changer leurs empreintes.
Les valeurs composites dans les diagnostics utilisent le schéma 1.1.

Pour 1G, maintenir l'inventaire `tools/files.txt` et enregistrer les scripts
Bash et cet inventaire en LF. `R` désigne les fichiers communs aux deux
installations et `F` les compléments du producteur. Le lecteur ne doit pas
importer le producteur. Refaire les paquets dans deux sorties neuves par
hôte, puis suivre les trois commandes de `TestRelease.lean` décrites dans
[DISTRIBUTION.md](DISTRIBUTION.md). Ne pas modifier les identités des exemples
pour faire passer une divergence. Les résultats, objets Lake, clés et
configurations locales ne font jamais partie des paquets.

1. Identifier le besoin et l'exemple qui devrait être accepté ou refusé.
   Distinguer une erreur de contrat, de preuve, de lecture ou d'environnement.
2. Présenter séparément les changements de sens, de racine, de noyau,
   d'axiomes ou de politique. Obtenir une revue humaine indépendante avant de
   remplacer une référence. Ne pas faire disparaître un échec en modifiant
   simultanément le témoin et son oracle.
3. Rejouer le certificat puis le corpus du [guide](README.md). Pour un nouveau
   refus vérifier le motif et l'absence de `CHECKED`, pas seulement un statut
   non nul. Conserver les cas invalides comme données, jamais comme code.
4. Pour la remise, préciser auteur et assistance IA, objectif, fichiers,
   changement de base de confiance, clauses affectées, provenance et licences,
   hôtes réellement utilisés, résultats et limites. Les empreintes d'une nouvelle
   candidature ne valent jamais approbation de cette candidature.

En cas de fausse acceptation ou désaccord, conserver les deux entrées et
sorties, suspendre la diffusion du verdict et avertir le responsable logique.
Ne pas ajouter de dépendance, choisir une licence de projet ou publier le
dossier sans décision du commanditaire.

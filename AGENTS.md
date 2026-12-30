# Pendula — règles de travail

- Lire `README.md`, `PROFILE.md` et `PROOF.md` pour le langage et le rejeu ;
  lire `INTEGRITY.md` pour les identités et références, `DIAGNOSTICS.md` pour
  les rapports et `DISTRIBUTION.md` pour les paquets. Les notes historiques
  décrivent leurs lots ; elles ne donnent pas de nouveau mandat.
- Le périmètre validé pour le chantier récent est Ubuntu x86-64 sous WSL 2.
  Ne pas annoncer Windows, Linux hors WSL 2, le natif, J1 ou la réception R6
  comme validés par les essais de ce chantier.
- Les `.pcert` sont des données. Rejouer depuis une copie de confiance ;
  ne jamais exécuter un certificat comme code. Respecter les identités des
  sources, les profils, les budgets, la séparation entre preuve et approbation
  et la distinction entre preuve K/2 et observation ELF.
- Comparer les faits et les codes de sortie, pas le texte traduit. Un
  certificat refusé ne réfute pas le programme ; un contrôle interrompu
  ou épuisé ne permet aucune conclusion positive.
- Travailler localement, par lots séparés. Ne pas fusionner les branches
  expérimentales, changer le lecteur officiel, modifier les protections,
  signer une référence, installer un outil ni envoyer de données sans
  autorisation explicite. La licence de Pendula doit être décidée avant
  toute diffusion ; la licence de la dépendance Lean ne la détermine pas.
- Ne pas ajouter de compte, chemin personnel, journal machine, jeton,
  configuration locale d'agent ou résultat privé aux sources suivies.

Voir `PROMPT-REPRISE.md` pour l'état du transfert et la reprise.

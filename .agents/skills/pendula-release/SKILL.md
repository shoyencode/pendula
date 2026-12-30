---
name: pendula-release
description: Préparer les deux paquets locaux de Pendula et comparer leurs rapports de réception, sans publication.
---

Lire `AGENTS.md`, `DISTRIBUTION.md` et `CONTRIBUTING.md`. Travailler depuis
les sources contrôlées par l'opérateur, pas depuis un paquet candidat.

1. **Préparation.** Relever l'hôte et la chaîne épinglée. Produire chaque
   archive deux fois et comparer les SHA-256. Ne pas inclure les outils
   tiers, décider d'une licence, approuver les empreintes ou publier.
2. **Opération.** Avec l'empreinte attendue de l'opérateur, installer dans
   des dossiers privés neufs les rôles `full` et `reader`. Conserver les
   diagnostics. Sous Windows, utiliser Lean sans modifier les protections.
3. **Réception.** Suivre `produce` sur chaque hôte puis `replay` avec
   l'échange opposé depuis les deux lecteurs. Ne transférer ni objets Lake
   ni instructions exécutables. Utiliser `compare` seulement lorsque les
   quatre dossiers sont disponibles.
4. **Relecture.** Une divergence, un refus inattendu ou un résultat manquant
   bloque la réception. Conserver les pièces ; ne pas changer les oracles.
   `LOCAL_REPORTS_MATCH` reste une observation locale, jamais une décision
   de qualité, de conformité juridique ou de publication.

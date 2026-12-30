# Noyau Pendula 01 — Contradiction linéaire bornée

## Contrat du premier contrôleur

Porter le calcul d'exclusion d'une **seule branche** du vérificateur K/2,
pas la construction des obligations, la recherche de certificats ou le
noyau général de Lean. Le pilote est écrit en Pendula et exécuté dans
l'interpréteur K/2 existant. `Verify.lean` garde le chemin Lean.

- Une ligne exprime `gauche <= droite`. Chaque membre contient un biais
  et deux coefficients, tous naturels représentés par des `I32` non
  négatifs. Une entrée contient exactement deux lignes et deux poids
  entiers parmi `0`, `1`, `2`. Mettre un poids à zéro pour ignorer une
  ligne ; les deux lignes doivent néanmoins avoir des champs valides.
- Combiner les deux lignes avec leurs poids, sans arrondi, troncature
  ni saturation. Le contrôleur renvoie `true` uniquement si le biais
  combiné gauche excède strictement le droit et si chacun de ses deux
  coefficients est au moins égal au coefficient droit correspondant.
  `false` signifie que le raisonnement fourni n'exclut pas la branche,
  jamais que la branche est satisfaisable. Aucun des deux résultats
  n'est un verdict de certificat.
- Coefficient ou biais négatif et poids hors plage : `error(Invalid)`.
  Intermédiaire supérieur à `2147483647` : arrêt sans résultat positif,
  avec `error(Limit)` ou le diagnostic de dépassement de l'évaluateur
  si celui-ci le détecte avant le retour. Préférer un refus explicite
  avant chaque addition. Une erreur de décodage ou un budget dépassé
  n'est pas un résultat `false` et ne valide rien.

Ce filtre est suffisant, pas complet. Une affectation non négative
qui satisfait les deux lignes satisfait leur somme pondérée. Avec
des coefficients gauches dominants, un biais gauche strictement
supérieur rend cette somme impossible. Cette justification concerne
les entiers exacts ; le passage par `I32` exige l'arrêt au débordement.

## Sortie attendue et suite

1. Comparer, pour les entrées en plage, les réponses du module Pendula
   à une application de `Formula.Branches.check` à une branche dans
   `Pendula/Proof/Logic.lean`. Utiliser le vrai frontal et l'évaluateur.
   Inclure zéro, égalité, domination insuffisante, somme réellement
   nécessaire, poids ou champs invalides, borne I32 et débordement.
   Les refus de forme et de limite doivent être contrôlés séparément.
2. Faire relire le module et son corpus. Le pilote ne couvre ni les
   naturels au-delà d'I32 ni les limites de production (32 emplacements,
   96 lignes par branche, 256 branches et 256 copies par branche). Les
   témoins, l'identité et la fraîcheur des sujets, les quatre obligations
   strictes et la validation des contre-exemples restent hors pilote.
3. Avant une bascule K/2, il faudra fixer une arithmétique exacte
   et des parcours bornés de taille suffisante, porter les témoins et
   l'exclusion complète, relier le contrôleur aux obligations reconstruites
   par le lecteur, et établir sa solidité avec revue indépendante.
   Comparer les verdicts, motifs et limites pour tous les profils
   annoncés sur Ubuntu x86-64/WSL 2. Toute acceptation sans justification
   ou divergence inexpliquée bloque la bascule. L'accord du corpus ne
   vaut pas preuve de solidité.

Lean reste outil d'amorçage et référence pendant la transition. Ni
publication, ni qualification J1, ni attestation R6, ni portage Windows.

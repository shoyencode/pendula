# Noyau K/2 — Arithmétique de préparation

`examples-noyau/Naturels.pdl` porte l'addition et l'ordre de naturels
représentés par deux chiffres `I32` en base `1073741824`. La valeur d'un
enregistrement est `high * Base + low`, avec chaque chiffre dans
`[0, Base)`. Les entrées non normalisées donnent `Invalid` ; une somme
hors représentation donne `Limit`. Aucun des deux motifs ne constitue
un résultat ou un verdict de preuve.

L'addition des chiffres bas produit au plus `2147483646`. La somme des
chiffres hauts, retenue incluse, produit au plus `2147483647`. Les deux
calculs tiennent donc en `I32` après validation des entrées. La retenue
donne la décomposition exacte en base `Base`. L'ordre compare les chiffres
hauts avant les chiffres bas ; un écart d'un chiffre haut domine tout
écart possible sur les chiffres bas.

Depuis la racine de la copie Linux, avec la chaîne habituelle :

```sh
lake --no-cache build +Pendula.Eval
lake --no-cache env lean -DwarningAsError=true --run TestNoyauNaturels.lean
```

Ce module dépasse `I32` sans élargir le langage. Il n'implémente ni le
produit, ni les parcours de formules, ni le branchement du lecteur. La
capacité de 60 bits est un choix d'essai, pas une borne établie sur les
certificats. Toute limite supplémentaire qui toucherait un certificat
est un écart à traiter avant de remplacer Lean.

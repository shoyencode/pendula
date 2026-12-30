# 2B — projection d'une transition unitaire

[Transitions.pdl](Transitions.pdl) fixe une interface expérimentale avec les
types et opérations K/2 de 2A, sans nouvelle syntaxe. `Etat` contient le
disponible, le total, la réservation visée par `id` et celle lue pour `observe`.
Les compteurs et les deux lectures doivent provenir du même état avant : si
`id = observe`, les deux lectures sont identiques. Pour observer un autre
identifiant, on garde le même état avant, la même cible, la même opération et
les mêmes arguments métier ; seuls `observe` et la lecture qu'il désigne
changent. A et B peuvent être observés dans le même appel. K/2 ne contrôle pas
la cohérence avec un état sous-jacent et deux observations indépendantes ne
prouvent pas la préservation globale. La projection ne fixe pas de capacité
de stockage.

Les quantités sont des `I32`. Les identifiants et titulaires sont codés en
I32 **pour l'appel** : le même identifiant a le même code et deux identifiants
distincts comparés ont des codes différents. Les codes de titulaires sont
également sans collision pour les titulaires de l'appel ; ils sont recopiés,
ni ordonnés ni calculés. Ce ne sont ni des identités persistantes ni un
format de stockage. `presente` distingue une réservation absente ; la
suppression rend la forme `false, 0, 0`.

`ok(etat)` remplace la projection avant par la projection retournée.
`error(motif)` n'apporte aucun état de remplacement : l'appelant conserve
son état intégral. La réservation décide dans l'ordre quantité non positive,
identifiant pris, stock insuffisant ; à égalité avec le disponible, elle
réussit. L'annulation restitue la quantité lue avant l'appel ou signale
l'absence.

Les clauses `res_*` et `ann_*` fixent les six issues et, en cas de succès,
tous les champs de la projection. Leurs calculs de quantité utilisent
`as_int` ; le corps reste en I32 contrôlé. La disposition K/2 de `reserver`
occupe 12 emplacements d'entrée et 9 par issue candidate, soit 30 avec
deux candidates ; `annuler` en occupe 28. Cela respecte la borne de largeur
du [profil 2.2](../PROOF.md), sans garantir ses autres budgets.

La règle d'état validée le 23 décembre 2026 conserve `I32` : le disponible
et les quantités réservées sont non négatifs, et leur somme exacte sur toutes
les réservations présentes ne dépasse pas le total, représentable en I32.
Ce n'est ni une précondition publique ni un nouveau motif métier.

Pour une réservation présente, le théorème conditionnel
`Pendula.Transitions.ann_succes_no_overflow` suppose le disponible et la
quantité visée non négatifs, leur somme au plus égale au total et le total
au plus égal à `2147483647`. Il établit que la somme est comprise entre zéro
et le total et que le contrôle `Front.fitsI32` l'accepte. La projection ne
voit pas la somme globale : elle utilise cette conséquence locale sans
établir la validité générale de l'état ni sa préservation (lot 2C).
Sans filtre ajouté, un enregistrement brut hors des états valides peut
encore produire `OVERFLOW`, une faute d'évaluation et non un refus métier.
Aucun verdict strict 2B n'est établi. L'interface ne stocke pas de collection
ni d'état partagé et ne définit ni loi entre appels ni théorème général de cadre.

Depuis la racine, avec la chaîne locale configurée comme dans le
[guide](../README.md) :

```text
lake --no-cache build +Pendula.Eval +Pendula.Proof.Comparison
lake --no-cache env lean -DwarningAsError=true ProofTransitions.lean
lake --no-cache env lean -DwarningAsError=true --run TestTransitions.lean
lake --no-cache env lean -DwarningAsError=true --run TestRecords.lean
```

Lean doit indiquer que le théorème ne dépend d'aucun axiome.
`TestTransitions.lean` contrôle les six issues, dont l'annulation qui atteint
exactement `2147483647`. Il vérifie séparément que `ann_succes` rejette une
issue candidate qui omet la restitution, et qu'une somme brute hors borne
donne `OVERFLOW`. `TestRecords.lean` contrôle la non-régression des
enregistrements de 2A. Ces essais ne prouvent ni le profil strict ni la
validité générale de l'état.

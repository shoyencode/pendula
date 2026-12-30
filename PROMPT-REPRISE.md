# Reprendre Pendula depuis cette archive

L'archive contient trois copies complètes des sources, consultables sans
Git ni ouverture préalable d'un projet. Elle ne contient pas de `.git`,
d'identité ou d'historique Git, de cache, d'outillage installé, de
configuration personnelle ni de campagne privée. C'est un transfert
de travail, pas une version publiée.

| Dossier dans l'archive | Contenu |
|---|---|
| `sources/main/` | Socle : langage, contrôleur officiel K/2 en Lean, éditeur 5A et verrou de reconstruction 5B. |
| `sources/experimental-k2/` | Candidat K/2 : `VerifyPendula.lean` exécute `verify`, `diff` et `mutations` sans charger `Pendula.Proof.Kernel`. Lean demeure l'hôte et l'évaluateur. |
| `sources/candidature-json-1.2/` | Candidature indépendante R2/R4 : JSON scalaire 1.2, provenance déclarée `UNKNOWN`. Ni fusionnée ni réceptionnée. |

## Prompt pour Claude Code

> Tu reprends Pendula, un langage expérimental à contrats intégrés et
> certificats rejouables. Réponds en français. Décompresse l'archive
> `Pendula-Transfert.zip` dans un dossier de travail vide et séparé.
> Si le ZIP n'est pas accessible à tes outils, demande son chemin local,
> pas l'ouverture d'un projet. Ne suppose pas que ton répertoire courant
> est la racine d'une des copies ni que les fichiers Claude y sont
> chargés automatiquement.
>
> Lis explicitement `sources/main/CLAUDE.md`, `sources/main/AGENTS.md`,
> `sources/main/README.md`, `sources/main/PROOF.md` et
> `sources/main/DIAGNOSTICS.md`, puis
> `sources/experimental-k2/NOYAU-K2-BRANCHES.md`.
> Pour ce premier tour, fais un état des lieux en lecture seule :
> confirme les trois copies, le banc réellement disponible, les
> différences utiles et le prochain lot minimum. N'implémente rien
> avant ma prochaine demande.
>
> Le chantier suspendu vise à remplacer le **contrôleur de certificats
> K/2**, pas à réimplémenter le noyau général de Lean ni à auto-héberger
> le compilateur. `Verify.lean` reste officiel. Le candidat calcule en
> Pendula la pondération des colonnes, l'évaluation demandée des témoins,
> le circuit booléen et la décision stricte. La reconstruction des
> obligations, l'encodage, l'interprétation et le rendu restent en Lean.
> Les liens entre les boucles vectorielles, l'accumulation, les reprises
> concrètes et le modèle restent à établir. La dernière contre-revue du
> candidat n'a pas donné d'avis final.
>
> Le seul banc retenu pour le chantier récent est Ubuntu x86-64/WSL 2.
> Les campagnes antérieures ont trouvé des faits concordants sur 13
> certificats, quatre `diff` et quatre `mutations` sur de vrais
> répertoires sources. Les pièces ne sont pas incluses. Les limites
> Lean et Pendula ne sont pas équivalentes. Ne pas déclarer Windows,
> le natif, J1 ou R6 validés. R6 a été reportée, pas levée :
> `loadedObjects=UNKNOWN`, `reception=INCOMPLETE`.
>
> Garde `sources/candidature-json-1.2/` séparé. Pour un futur lot JSON,
> vérifier une vraie fixture 1.2 positive, le rejet de 1.2 sans
> provenance et le rejet d'une version réellement inconnue (p. ex. 1.4).
> Ne fusionne rien ni ne change le moteur officiel, n'installe rien,
> ne publie rien et ne change pas les protections sans autorisation
> explicite. La licence de Pendula reste à décider avant toute diffusion.
> Ne réintroduis ni identité personnelle ni dépendance à l'état d'un agent.

## Repères pour un futur lot autorisé

Utiliser une copie sous Ubuntu/WSL 2, sans cache `.lake`, avec
Lean/Lake 4.37.1 sur le `PATH` (révision publique
`6be762c4573d467cf3159beda61a8e74cc269a36`). Exécuter chaque commande
depuis le dossier source concerné, par exemple via un sous-shell ;
la session Claude Code elle-même peut rester dans un autre dossier.

- Socle : `lake --no-cache build Pendula`, puis
  `lake --no-cache env lean -DwarningAsError=true --run TestCompiler.lean`
  et la même commande pour `TestProof.lean`.
- Rejeu comparatif : depuis `sources/main/`, produire un `.pds` et un
  `.pcert` à partir de `examples-precise/` avec `Main.lean snapshot`
  puis `Main.lean prove`. Depuis une copie neuve de
  `sources/experimental-k2/`, construire `+Pendula.PilotCommand`,
  puis utiliser `lake --no-cache env lean --run VerifyPendula.lean verify
  SNAPSHOT CERTIFICATE SOURCES`, avec des chemins explicites vers les
  artefacts produits et les sources capturées. Pour vérifier
  l'indépendance du candidat, constater l'absence de `Kernel.olean`
  dans cette copie, pas dans celle qui produit le certificat.

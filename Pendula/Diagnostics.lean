import Pendula.Proof.Report

set_option autoImplicit false

namespace Pendula.Diagnostics

open Lean Pendula.Front Pendula.Proof

inductive Language where
  | fr | en
  deriving BEq, Inhabited

structure PilotLimits where
  visits : Nat
  visitsPerCall : Nat
  workItems : Nat
  formulaDepth : Nat

structure Options where
  language : Language := .fr
  verbose : Bool := false
  json : Bool := false
  pilot : Option PilotLimits := none
  deriving Inhabited

def Options.localize (o : Options) (fr en : String) := if o.language == .fr then fr else en

structure Message where
  code : String
  category : String
  text : String
  suggestion : String

-- The catalogue consumes facts; no caller uses the translated strings to decide a status.
def message (o : Options) (tag : String) : Message :=
  let tr := o.localize
  match tag with
  | "NON_UNIQUE" => ⟨"P1001", "contract",
    tr "Le contrat autorise plusieurs résultats pour la même entrée."
       "The contract allows several results for the same input.",
    tr "Précisez le résultat attendu dans chaque cas, y compris aux bornes."
       "Specify the expected result for each case, including boundary values."⟩
  | "EMPTY_DOMAIN" => ⟨"P1002", "contract",
    tr "Aucune entrée du type déclaré ne satisfait les préconditions."
       "No input of the declared type satisfies the preconditions.",
    tr "Comparez les bornes et les constantes avec un appel qui devrait être autorisé."
       "Compare the bounds and constants with a call that should be allowed."⟩
  | "CONTRADICTORY_POST" => ⟨"P1003", "contract",
    tr "Les garanties excluent toute réponse pour cette entrée."
       "The guarantees rule out every result for this input.",
    tr "Vérifiez ensemble les clauses applicables à cette entrée avant de modifier le corps."
       "Review all clauses that apply to this input before changing the implementation."⟩
  | "NO_RESULT" => ⟨"P1004", "contract",
    tr "Aucune réponse admise, mais certaines clauses pourraient être indéfinies."
       "No result is allowed, but some clauses may be undefined.",
    tr "Vérifiez d'abord les calculs des postconditions." "Check the postcondition computations first."⟩
  | "UNDEFINED_PRE" | "UNDEFINED_POST" => ⟨if tag == "UNDEFINED_PRE" then "P1005" else "P1006",
    "contract", tr "Un calcul de la clause dépasse les bornes I32."
      "A computation in the clause exceeds the I32 range.",
    tr "Vérifiez la garde ou utilisez as_int avant l'opération si la règle porte sur les entiers mathématiques."
      "Check the guard or use as_int before the operation if the rule concerns mathematical integers."⟩
  | "PRECONDITION" => ⟨"P1101", "execution",
    tr "Cet appel ne respecte pas la précondition de la fonction appelée."
       "This call violates the callee's precondition.",
    tr "Contrôlez les arguments au site d'appel et traitez le cas hors domaine."
       "Check the arguments at the call site and handle the out-of-domain case."⟩
  | "POSTCONDITION" => ⟨"P1102", "execution",
    tr "Le résultat renvoyé ne respecte pas la garantie indiquée."
       "The returned result violates the indicated guarantee.",
    tr "Rejouez cette entrée et corrigez la branche concernée sans affaiblir le contrat."
       "Replay this input and correct the branch without weakening the contract."⟩
  | "OVERFLOW" => ⟨"P1103", "execution",
    tr "Ce calcul intermédiaire sort de la plage I32." "This intermediate computation exceeds the I32 range.",
    tr "Traitez la borne avant le calcul. Un résultat final dans la plage ne suffit pas."
       "Handle the boundary before computing. A final result in range is not sufficient."⟩
  | "SYMBOLIC_LIMIT" => ⟨"P1201", "proof",
    tr "Le contrôle n'a pas permis de conclure." "The check was inconclusive.",
    tr "Simplifiez la fonction nommée ou son contrat : moins de branches, de clauses ou d'appels. Cette limite ne réfute pas le programme."
       "Simplify the named function or its contract: fewer branches, clauses or calls. This limit does not refute the program."⟩
  | "OPEN" | "EVAL_LIMIT" | "KERNEL_STEPS" | "KERNEL_MEMORY" | "KERNEL_DEPTH"
  | "KERNEL_INTERRUPTED" | "BRANCH_LIMIT" | "INPUT_LIMIT" | "K2_PILOT_LIMIT"
  | "TABLE_UNSUPPORTED" | "INDETERMINATE" => ⟨"P1201", "proof",
    tr "Le contrôle n'a pas permis de conclure." "The check was inconclusive.",
    tr "Examinez l'obligation et la limite indiquée. Une recherche inachevée ne réfute pas la règle."
       "Inspect the obligation and reported limit. An unfinished search does not refute the rule."⟩
  | "EVALUATOR_DISAGREEMENT" => ⟨"P1202", "proof",
    tr "Le témoin n'a pas été reproduit par l'évaluateur." "The evaluator did not reproduce the witness.",
    tr "Conservez le paquet et les deux résultats pour une revue indépendante."
       "Keep the package and both results for independent review."⟩
  | "TOOLCHAIN_UNAVAILABLE" => ⟨"P1204", "infrastructure",
    tr "Le contrôleur ne trouve pas Lean." "The checker cannot locate Lean.",
    tr "Ajoutez le dossier bin de Lean 4.37.1 au PATH de ce terminal."
       "Add Lean 4.37.1's bin directory to this terminal's PATH."⟩
  | "CERT_REJECTED" => ⟨"P1203", "certificate",
    tr "Certificat refusé. Cela ne réfute pas le programme."
       "Certificate rejected. This does not refute the program.",
    tr "Vérifiez le profil et l'identité du paquet, puis régénérez le certificat dans un nouveau fichier."
       "Check the profile and snapshot identity, then regenerate the certificate in a new file."⟩
  | "STALE" | "SNAPSHOT_CHANGED" | "CONFIG_CHANGED" => ⟨"P1301", "integrity",
    tr "Les entrées ont changé. Ce résultat est périmé." "Inputs have changed. This result is stale.",
    tr "Figez les sources actuelles et produisez un nouveau certificat."
       "Capture the current sources and produce a new certificate."⟩
  | "SNAPSHOT_ID" | "SNAPSHOT_CONFLICT" | "SNAPSHOT_NONCANONICAL" | "PROFILE_CHANGED" =>
    ⟨"P1302", "integrity", tr "L'identité ou le profil du paquet ne correspond pas."
        "The snapshot identity or profile does not match.",
      tr "Reprenez le paquet original, sans le renommer." "Use the original snapshot without renaming it."⟩
  | "AUTHORITY_UNAVAILABLE" | "AUTHORITY_EXPIRED" | "AUTHORITY_CHANGED"
  | "REFERENCE_MISMATCH" | "SIGNATURE_REJECTED" => ⟨"P1303", "approval",
    tr "L'approbation externe n'est pas établie." "External approval has not been established.",
    tr "Demandez au responsable de vérifier la référence et les autorisations."
       "Ask the reviewer to check the reference and permissions."⟩
  | "CONFIG" => ⟨"P1401", "configuration",
    tr "Sélection de fichiers absente ou invalide." "Missing or invalid file selection.",
    tr "Donnez les trois chemins ou renseignez snapshot, certificate et sources dans pendula.verify.json."
       "Pass three paths or specify snapshot, certificate and sources in pendula.verify.json."⟩
  | "USAGE" => ⟨"P1402", "usage", tr "Arguments invalides." "Invalid arguments.",
    tr "Vérifiez les chemins et les options --format text|json, --lang fr|en et --verbose."
       "Check the paths and options --format text|json, --lang fr|en and --verbose."⟩
  | "TYPE" | "RESULT_TYPE" | "ARGUMENT" | "ARITY" | "CANDIDATE_TYPE" => ⟨"P1501", "typing",
    tr "Les types ou les arguments ne correspondent pas." "Types or arguments do not match.",
    tr "Comparez les types déclarés et les valeurs de chaque branche."
       "Compare the declared types and the values in each branch."⟩
  | "SHADOW" | "DUPLICATE" | "DUPLICATE_IMPORT" | "DUPLICATE_MODULE" => ⟨"P1502", "resolution",
    tr "Ce nom est déjà utilisé." "This name is already in use.",
    tr "Supprimez le doublon ou choisissez un nom distinct." "Remove the duplicate or use a distinct name."⟩
  | "MISSING_MODULE" => ⟨"P1506", "resolution",
    tr "Le module importé ne figure pas dans les sources." "The imported module is missing from the sources.",
    tr "Ajoutez le fichier .pdl du module et vérifiez la casse de son nom."
       "Include the module's .pdl file and check the spelling and case of its name."⟩
  | "IMPORT_REQUIRED" | "UNKNOWN_NAME" | "ENTRY" | "IMPORT_CYCLE"
  | "CALL_REQUIRED" | "CALL_SCOPE" | "NOT_CALLABLE" | "LOGIC_ONLY" | "RESULT_SCOPE" =>
    ⟨"P1503", "resolution", tr "Le nom ou l'appel n'est pas valide dans ce contexte."
        "This name or call is not valid in this context.",
      tr "Vérifiez la déclaration, la portée et les imports directs, sans cycle."
         "Check the declaration, scope and direct imports for missing names or cycles."⟩
  | "CASE_MISSING" | "UNKNOWN_ERROR" => ⟨"P1504", "typing",
    tr "Les cas ne correspondent pas au type Result." "The cases do not match the Result type.",
    tr "Traitez chaque motif d'erreur déclaré exactement une fois."
       "Handle each declared error exactly once."⟩
  | "TABLE_CAPACITY" => ⟨"P1701", "typing",
    tr "La seule capacité déclarable est le jeton 2." "The only supported capacity token is 2.",
    tr "Déclarez la table avec [2]." "Declare the table with [2]."⟩
  | "TABLE_PAYLOAD" => ⟨"P1702", "typing",
    tr "La charge de la table n'a pas le type attendu." "The table payload has the wrong type.",
    tr "Utilisez un record visible avec quantite:I32 puis titulaire:I32."
       "Use a visible record with quantite:I32 followed by titulaire:I32."⟩
  | "TABLE_PLACEMENT" => ⟨"P1703", "typing",
    tr "La table ou sa primitive est interdite ici." "The table or table primitive is not allowed here.",
    tr "Vérifiez l'emplacement de la déclaration, du type ou de la primitive."
       "Check where the declaration, type or primitive is used."⟩
  | "TABLE_LITERAL" => ⟨"P1704", "typing",
    tr "Cet argument n'est pas une valeur de table valide." "This argument is not a valid table value.",
    tr "Donnez le nom qualifié exact et au plus deux triplets I32 de clés distinctes."
       "Use the exact qualified name and at most two I32 triples with distinct keys."⟩
  | "TABLE_COMPARISON_UNSUPPORTED" => ⟨"P1705", "proof",
    tr "Ce profil ne compare pas les bibliothèques à tables."
       "This profile does not compare libraries containing tables.",
    tr "N'interprétez pas ce refus comme un verdict de comparaison."
       "Do not interpret this refusal as a comparison verdict."⟩
  | "LEX_CHAR" | "LEX_CONTROL" | "LEX_COMMENT" | "SYNTAX" | "UTF8" | "NO_SOURCE"
  | "SOURCE" | "SOURCE_NAME" | "SOURCE_ROOT" | "NOT_REGULAR" => ⟨"P1505", "source",
    tr "La source ne peut pas être lue comme un module Pendula." "The source cannot be read as a Pendula module.",
    tr "Vérifiez le fichier .pdl, son encodage UTF-8 et la syntaxe à l'emplacement indiqué."
       "Check the .pdl file, its UTF-8 encoding and the syntax at the reported location."⟩
  | "UNKNOWN_RECORD" => ⟨"P1601", "resolution",
    tr "Ce type d'enregistrement n'est pas défini ici." "This record type is not defined here.",
    tr "Déclarez le type avant son emploi ou qualifiez-le par un module importé directement."
       "Declare the type before use or qualify it with a directly imported module."⟩
  | "EMPTY_RECORD" => ⟨"P1602", "typing",
    tr "Un enregistrement doit contenir au moins un champ." "A record needs at least one field.",
    tr "Ajoutez un champ nommé et son type." "Add a named field and its type."⟩
  | "DUPLICATE_FIELD" => ⟨"P1603", "typing",
    tr "Ce champ apparaît plusieurs fois." "This field appears more than once.",
    tr "Conservez une seule occurrence de chaque champ." "Keep only one occurrence of each field."⟩
  | "MISSING_FIELD" => ⟨"P1604", "typing",
    tr "Il manque un champ dans la valeur construite." "The constructed value is missing a field.",
    tr "Donnez explicitement une valeur à chaque champ déclaré." "Supply a value for every declared field."⟩
  | "UNKNOWN_FIELD" => ⟨"P1605", "resolution",
    tr "Ce type ne déclare pas ce champ." "This type has no such field.",
    tr "Vérifiez le nom exact du champ et le type de la valeur." "Check the field spelling and the value's type."⟩
  | "NOT_RECORD" => ⟨"P1606", "typing",
    tr "La valeur avant le point n'est pas un enregistrement." "The value before the dot is not a record.",
    tr "Sélectionnez un champ sur un enregistrement, après avoir traité Result si nécessaire."
       "Select a field on a record, matching on Result first if needed."⟩
  | "RECORD_LIMIT" => ⟨"P1607", "typing",
    tr "Le type développé contient trop de champs imbriqués." "The expanded record type is too large.",
    tr s!"Limitez le schéma à {maxRecordNodes} nœuds, racine comprise."
       s!"Limit the layout to {maxRecordNodes} nodes including the root."⟩
  | "COMP-1" => ⟨"P2001", "compatibility",
    tr "La nouvelle version refuse une entrée précédemment admise."
       "The new version rejects a previously allowed input.",
    tr "Conservez l'ancien domaine ou faites approuver la rupture."
       "Preserve the old domain or request approval for a breaking change."⟩
  | "COMP-2" => ⟨"P2002", "compatibility",
    tr "La nouvelle garantie permet une réponse exclue auparavant."
       "The new guarantee allows a previously excluded result.",
    tr "Comparez les postconditions et rétablissez la garantie attendue."
       "Compare the postconditions and restore the expected guarantee."⟩
  | "REVERSE-1" | "REVERSE-2" => ⟨"P2005", "mutation",
    tr "La nouvelle promesse ne peut pas être remplacée par l'ancienne."
       "The original promise cannot replace the new one.",
    tr "Examinez la différence de domaine ou de garanties avant de retenir cette variation."
       "Review the domain or guarantee change before retaining this variation."⟩
  | "BEHAVIOR" => ⟨"P2006", "mutation",
    tr "Les résultats diffèrent et chacun respecte les clauses de sa version."
       "The results differ and each satisfies its version's contract.",
    tr "Confirmez que cette liberté est voulue ou précisez la garantie."
       "Confirm that this freedom is intentional or clarify the guarantee."⟩
  | "REMOVED" | "SIGNATURE_CHANGED" => ⟨"P2003", "compatibility",
    tr "L'ancienne interface n'est plus disponible à l'identique."
       "The old interface is no longer available unchanged.",
    tr "Rétablissez la signature ou indiquez comment migrer l'appel."
       "Restore the signature or document how to migrate the call."⟩
  | "NOT_TOTAL" => ⟨"P2004", "compatibility",
    tr "Les conditions du raffinement ne sont pas établies." "Refinement prerequisites are not established.",
    tr "Vérifiez le domaine, la totalité et la définition des clauses des deux versions."
       "Check the domain, totality and definedness of both versions."⟩
  | "VECTOR_INDEX" => ⟨"P1801", "execution",
    tr "Cet indice est en dehors du vecteur." "This index is outside the vector.",
    tr "Comparez l'indice à vec_length avant de lire ou de remplacer un élément."
       "Check the index against vec_length before reading or replacing an item."⟩
  | "ITERATE_COUNT" => ⟨"P1802", "execution",
    tr "Le nombre d'itérations est négatif." "The iteration count is negative.",
    tr "Traitez ce cas avant iterate." "Handle that case before iterate."⟩
  | "VECTOR_LIMIT" => ⟨"P1803", "execution",
    tr "Le vecteur dépasse la taille permise." "The vector is larger than allowed.",
    tr s!"Gardez au plus {maxVectorItems} éléments dans un vecteur."
       s!"Keep at most {maxVectorItems} items in a vector."⟩
  | "VECTOR_SCOPE" | "ITERATE_SCOPE" => ⟨"P1804", "typing",
    tr "Les vecteurs et iterate ne sont pas permis ici." "Vectors and iterate are not allowed here.",
    tr "Employez-les dans le corps d'une fonction, et ne comparez pas des vecteurs avec = ou !=."
       "Use them in a function body, and do not compare vectors with = or !=."⟩
  | "READER_VECTOR_UNSUPPORTED" | "READER_ITERATE_UNSUPPORTED" => ⟨"P1805", "proof",
    tr "La preuve ne prend pas encore en charge les vecteurs ni iterate. Cela ne réfute pas le programme."
       "The official checker does not support vectors or iterate yet. This does not refute the program.",
    tr "Retirez-les de la bibliothèque à prouver, ou contrôlez-la par des exécutions."
       "Remove them from the library to be proved, or check it by running it."⟩
  | _ => ⟨"P1900", "infrastructure",
    tr "L'opération n'a pas pu aboutir." "The operation could not complete.",
    tr "Vérifiez les fichiers, les droits et la version des outils." "Check files, permissions and tool versions."⟩

partial def valueJson : Value → Json
  | .num n => toJson n
  | .vector items => toJson items
  | .truth b => toJson b
  | .record name fields => Json.mkObj [("kind", .str "record"), ("type", .str name),
      ("fields", Json.mkObj (fields.map fun (k,v) => (k, valueJson v)))]
  | .table name entries => Json.mkObj [("kind", .str "table"), ("type", .str name),
      ("entries", .arr (entries.toArray.map fun e => Json.mkObj [
        ("key", toJson e.key), ("quantite", toJson e.quantite), ("titulaire", toJson e.titulaire)]))]
  | .success x => Json.mkObj [("kind", .str "ok"), ("value", valueJson x)]
  | .failure reason => Json.mkObj [("kind", .str "error"), ("reason", .str reason)]

def witnessJson (w : Witness) : Json :=
  Json.mkObj [
    ("inputs", Json.mkObj (w.inputs.map fun (k,v) => (k, valueJson v))),
    ("allowedResults", toJson (w.allowed.map valueJson)),
    ("candidate", toJson (w.candidate.map valueJson)),
    ("before", toJson (w.before.map valueJson)), ("after", toJson (w.after.map valueJson))]

def obligationKey : String → String
  | "domain" => "domain_inhabited"
  | "execution" => "total_correctness"
  | "defined" => "postconditions_defined"
  | "unique" => "result_uniqueness"
  | "alternative" => "permitted_result"
  | other => other

private def detail (o : Options) (e : Issue) : String :=
  match o.language, e.expected, e.actual with
  | .fr, _, _ => e.detail
  | .en, some expected, some actual => s!"Expected {expected}, found {actual}"
  | .en, _, _ =>
    match e.tag with
    | "UNKNOWN_NAME" => "Declare the name before using it."
    | "RESULT_SCOPE" => "result is available only inside a postcondition."
    | "LOGIC_ONLY" => "as_int is available only inside contracts."
    | "CALL_SCOPE" => "Calls are not allowed inside a contract or constant."
    | "TYPE" => "A numeric value is required."
    | "RESULT_TYPE" => "A Result value is required."
    | "IMPORT_CYCLE" => "The modules form an import cycle."
    | "SYNTAX" | "LEX_CHAR" => s!"Token: {(e.location.map (·.text)).getD "<end>"}"
    | "LEX_CONTROL" => "A control character is not permitted here."
    | "LEX_COMMENT" => "Check block comment delimiters. Nesting is not supported."
    | "NO_SOURCE" => "Provide at least one source file."
    | "EVAL_LIMIT" => "Evaluation budget exhausted."
    | "VECTOR_INDEX" => "The index is negative or past the last item."
    | "ITERATE_COUNT" => "The number of iterations is negative."
    | "VECTOR_LIMIT" => s!"Too many items: {e.detail}"
    | "VECTOR_SCOPE" => "This vector operation is not supported here."
    | "ITERATE_SCOPE" => "iterate is allowed only in a function body."
    | "READER_VECTOR_UNSUPPORTED" => "Vectors are not supported by the proof yet."
    | "READER_ITERATE_UNSUPPORTED" => "iterate is not supported by the proof yet."
    | _ => e.detail

private def lineAt (sources : List Snapshot.Input) (t : Token) : Option (List String × String) := do
  let file ← sources.find? (·.path == t.file)
  let lines := file.text.splitOn "\n"
  let line ← lines[t.line - 1]?
  return (lines.take (t.line - 1), (line.dropSuffix "\r").toString)

private def width (t : Token) := if t.text == "<fin>" then 0 else t.text.length

def locationJson (sources : List Snapshot.Input) (t : Token) : Json := Id.run do
  let mut fields := [("file", toJson t.file), ("line", toJson t.line), ("column", toJson t.column),
    ("endLine", toJson t.line), ("endColumn", toJson (t.column + width t))]
  if let some (previous, line) := lineAt sources t then
    let col := (line.take (t.column - 1)).toString.utf8ByteSize
    let raw := previous.foldl (fun n s => n + s.utf8ByteSize + 1) col
    let lf := raw - (previous.filter (·.endsWith "\r")).length
    let size := if width t == 0 then 0 else t.text.utf8ByteSize
    fields := fields ++ [("rawByteStart", toJson raw), ("rawByteEnd", toJson (raw + size)),
      ("normalizedByteStart", toJson lf), ("normalizedByteEnd", toJson (lf + size))]
  return Json.mkObj fields

def findingJson (o : Options) (sources : List Snapshot.Input) (f : Finding)
    (status := "REFUTED") : Json :=
  let e := f.issue
  let m := message o e.tag
  Json.mkObj [
    ("code", toJson m.code), ("kind", toJson e.tag), ("severity", .str "error"),
    ("status", toJson (if ["OPEN", "NOT_TOTAL", "K2_PILOT_LIMIT"].contains e.tag then "INDETERMINATE" else status)),
    ("category", toJson m.category), ("message", toJson m.text), ("suggestion", toJson m.suggestion),
    ("function", toJson (f.operation <|> e.owner)), ("owner", toJson e.owner),
    ("sourceVersion", .str (if f.baseline then "baseline" else "current")),
    ("clause", toJson (e.clause.map (·.text))), ("clauses", toJson (f.clauses.map (·.text))),
    ("location", toJson (e.location.map (locationJson sources))),
    ("clauseLocation", toJson (e.clause.map (locationJson sources))),
    ("obligation", toJson (f.obligation.map obligationKey)), ("reason", toJson f.reason),
    ("expected", toJson e.expected), ("actual", toJson e.actual),
    ("observedResult", toJson (e.observedResult.map valueJson)),
    ("detail", toJson (detail o e)), ("counterexample", toJson (f.witness.map witnessJson))]

private def spaces (n : Nat) := String.ofList (List.replicate n ' ')
private def safe (s : String) := s.map fun c => if c.toNat < 32 || c.toNat == 127 then '?' else c

def findingText (o : Options) (sources : List Snapshot.Input) (f : Finding)
    (comparison := false) : String := Id.run do
  let e := f.issue
  let m := message o e.tag
  let tr := o.localize
  let mut lines := #[s!"{tr "erreur" "error"}[{m.code}] {m.text} ({e.tag})"]
  if f.baseline then lines := lines.push (tr "  Version de référence :" "  Baseline:")
  else if comparison then lines := lines.push (tr "  Version proposée :" "  Current version:")
  if let some t := e.location then
    lines := lines.push s!"  {safe t.file}:{t.line}:{t.column}"
    if let some (_, line) := lineAt sources t then
      let indent := ((line.take (t.column - 1)).toString.replace "\t" "    ").length
      lines := lines.push ("  | " ++ safe (line.replace "\t" "    "))
      lines := lines.push ("  | " ++ spaces indent ++ String.ofList (List.replicate (max 1 (width t)) '^'))
  if let some root := f.operation <|> e.owner then
    let owner := e.owner.getD root
    let name := if owner == root then root else root ++ " -> " ++ owner
    let labels := if f.clauses.isEmpty then e.clause.toList else f.clauses
    let suffix := if labels.isEmpty then "" else " : " ++ String.intercalate ", " (labels.map (·.text))
    lines := lines.push ("  " ++ name ++ suffix)
  if let some t := e.clause then
    if e.location != some t then
      lines := lines.push s!"  Clause : {safe t.file}:{t.line}:{t.column}"
  if let some v := e.observedResult then
    lines := lines.push s!"  {tr "Résultat observé" "Observed result"} : {v.render}"
  if let some w := f.witness then
    let args := w.inputs.map fun (k,v) => k ++ "=" ++ v.render
    lines := lines.push s!"  {tr "Entrée" "Input"} : ({String.intercalate ", " args})"
    unless w.allowed.isEmpty do
      lines := lines.push s!"  {tr "Résultats permis" "Allowed results"} : {String.intercalate ", " (w.allowed.map Value.render)}"
    if let some v := w.candidate then lines := lines.push s!"  {tr "Résultat examiné" "Candidate result"} : {v.render}"
    if let some v := w.before then lines := lines.push s!"  {tr "Avant" "Before"} : {v.render}"
    if let some v := w.after then lines := lines.push s!"  {tr "Après" "After"} : {v.render}"
  if let some reason := f.reason then
    let why := match reason with
      | "INPUT_LIMIT" => tr "Les entrées et les deux résultats candidats dépassent le nombre d'emplacements du profil."
        "The inputs and two candidate results exceed the profile's slot limit."
      | "BRANCH_LIMIT" => tr "La formule dépasse les limites de développement." "Formula expansion exceeds the limits."
      | "SPLIT_BUDGET" => tr "La découpe en cas n'a pas été essayée : trop de travail déjà perdu sur ces sources. La fonction peut être prouvée dans un dossier plus petit."
        "The case split was not tried: too much work was already thrown away on these sources. The function may be proved in a smaller source folder."
      | "ELIMINATION_LIMIT" => tr "Le calcul dépasse le budget d'élimination." "The elimination budget was exceeded."
      | "NO_DERIVATION" => tr "Aucune justification disponible." "No derivation is available."
      | "ALTERNATIVE_UNKNOWN" => tr "On ignore si une autre réponse est permise." "Another result may or may not be allowed."
      | _ => ""
    lines := lines.push s!"  {f.obligation.getD e.tag} : {why} ({reason})"
  if !e.detail.isEmpty && e.tag != "PRECONDITION" && e.tag != "POSTCONDITION" then
    for line in (detail o e).splitOn "\n" do lines := lines.push ("  " ++ safe line)
  lines := lines.push ("  " ++ tr "À vérifier : " "Next: " ++ m.suggestion)
  return String.intercalate "\n" lines.toList

end Pendula.Diagnostics

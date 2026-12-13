import RelationalCompatibility

/-! Run from the repository root in a fresh process after `lake build`.
Use the kernel dependency traversal underlying `#print axioms`, not a search
for tactic names. Include private helpers, definitions, and generated declarations. -/

open Lean in
run_cmd do
  let env ← getEnv
  let root := `RelationalCompatibility
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for path in ← (System.FilePath.mk "RelationalCompatibility").walkDir do
    if path.extension == some "lean" then
      let modName := (path.withExtension "").components.foldl Name.str .anonymous
      unless (env.getModuleIdx? modName).isSome do
        throwError "Verified source is not imported by the public library: {path}"
  for modName in env.header.moduleNames do
    if (`lean).isPrefixOf modName then
      throwError "Historical draft imported into the verified library: {modName}"
  let mut declarations := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if root.isPrefixOf env.header.moduleNames[idx]! then
        declarations := declarations.push name
  if declarations.isEmpty then throwError "No verified library declarations were audited"
  -- Share the visited set on the normal path; identify the offending
  -- declaration individually if an unapproved transitive axiom is found.
  let traversal := declarations.forM CollectAxioms.collect
  let (_, report) := (traversal.run env).run {}
  let unexpected := report.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    for name in declarations do
      let bad := (← collectAxioms name).filter fun ax => !allowed.contains ax
      unless bad.isEmpty do throwError "{name} depends on unapproved axioms: {bad}"
    throwError "Unexpected axioms: {unexpected}"
  logInfo m!"Audited {declarations.size} compiled project declarations; axioms: {report.axioms.qsort Name.lt}"

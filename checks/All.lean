import OR03Audit
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let expected : List String := ["OR01", "OR01Arum", "OR01Checks", "OR01Continuum", "OR01Contraction", "OR01Defs", "OR01Family", "OR01Feasible", "OR01Four", "OR01Gauss", "OR01General", "OR01Main", "OR01Noise", "OR01Pair", "OR01Ratio", "OR01Sharp", "OR01Softmax", "OR01Three", "OR01Threshold", "OR01Two", "OR02", "OR02Audit", "OR02Book", "OR02Bridge", "OR02Chain", "OR02Character", "OR02Classification", "OR02Dynamic", "OR02Endogenous", "OR02Exist", "OR02Grid", "OR02GridDesign", "OR02GridMult", "OR02GridThm", "OR02GridTools", "OR02Gumbel", "OR02GumbelMean", "OR02Horizon", "OR02Interaction", "OR02Ladder", "OR02Law", "OR02Levels", "OR02Logit", "OR02Long", "OR02LongCrra", "OR02LongTools", "OR02Mixed", "OR02Noise", "OR02Odd", "OR02OddOrder", "OR02Order", "OR02Pair", "OR02Parity", "OR02Perpetual", "OR02Pool", "OR02Private", "OR02Reentry", "OR02Response", "OR02Rough", "OR02Scale", "OR02Smooth", "OR02SmoothSource", "OR02SmoothTools", "OR02Source", "OR02Static", "OR02Threshold", "OR02TwoPeriod", "OR02Types", "OR02TypesChecks", "OR02Wide", "OR02Yellott", "OR03Aligned", "OR03Audit", "OR03Combined", "OR03Compare", "OR03Count", "OR03ExtraDefs", "OR03ExtraGrid", "OR03ExtraGridOpt", "OR03ExtraGridPrice", "OR03ExtraLimit", "OR03ExtraLimitBellman", "OR03ExtraLimitCash", "OR03ExtraLimitPrice", "OR03ExtraPrice", "OR03ExtraRoot", "OR03Five", "OR03FloorDefs", "OR03FloorLaw", "OR03Grid", "OR03GridCollapse", "OR03GridFull", "OR03GridFullDefs", "OR03GridFullOpt", "OR03GridFullPrice", "OR03GridGumbel", "OR03GridSelect", "OR03Limit", "OR03LimitBellman", "OR03LimitCash", "OR03LimitCommon", "OR03LimitExpect", "OR03LimitFull", "OR03LimitLaw", "OR03LimitMesh", "OR03LimitPolicy", "OR03LimitPrice", "OR03LimitQuote", "OR03LimitRevenue", "OR03LimitSync", "OR03LimitTail", "OR03Main", "OR03Menu", "OR03Observed", "OR03Odds", "OR03Post", "OR03Raw", "OR03Receipts", "OR03Roots", "OR03Scalar", "OR03Spec", "OR03Three", "OR03ThreeGrid", "OR03Timing", "OR03TimingAfter", "OR03TimingBefore", "OR03TimingBounds", "OR03TimingCore", "OR03TimingDefs", "OR03TimingFixed", "OR03TimingProb", "OR03TimingStrict", "ProofCheck", "Typed", "Witness"]
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut mods : Array Name := #[]
  let mut used : NameSet := {}
  let mut own : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless expected.contains m.toString do continue
    mods := mods.push m
    for c in env.header.moduleData[i]!.constNames do
      decls := decls + 1
      let some ci := env.find? c | throwError "declaration not found {c}"
      if let ConstantInfo.thmInfo _ := ci then
        unless c.isInternal do thms := thms + 1
      if let ConstantInfo.axiomInfo _ := ci then own := own.push c
      for a in ← liftCoreM (collectAxioms c) do used := used.insert a
  for t in expected do
    unless mods.any (fun m => m.toString == t) do throwError "absent module {t}"
  logInfo m!"audited modules: {mods.toList}"
  logInfo m!"modules: {mods.size}, declarations checked: {decls}, theorems and lemmas among them: {thms}"
  logInfo m!"axioms used anywhere: {used.toList}"
  logInfo m!"axioms declared in these modules: {own.toList}"
  for a in used.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"
  unless own.isEmpty do throwError "the modules declare axioms"

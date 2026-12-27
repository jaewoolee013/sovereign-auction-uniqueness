import OR01
import OR01Arum
import OR01Checks
import OR01Continuum
import OR01Contraction
import OR01Defs
import OR01Family
import OR01Feasible
import OR01Four
import OR01Gauss
import OR01General
import OR01Main
import OR01Noise
import OR01Pair
import OR01Ratio
import OR01Sharp
import OR01Softmax
import OR01Three
import OR01Threshold
import OR01Two
import OR02
import OR02Audit
import OR02Book
import OR02Bridge
import OR02Chain
import OR02Character
import OR02Classification
import OR02Dynamic
import OR02Endogenous
import OR02Exist
import OR02Grid
import OR02GridDesign
import OR02GridMult
import OR02GridThm
import OR02GridTools
import OR02Gumbel
import OR02GumbelMean
import OR02Horizon
import OR02Interaction
import OR02Ladder
import OR02Law
import OR02Levels
import OR02Logit
import OR02Long
import OR02LongCrra
import OR02LongTools
import OR02Mixed
import OR02Noise
import OR02Odd
import OR02OddOrder
import OR02Order
import OR02Pair
import OR02Parity
import OR02Perpetual
import OR02Pool
import OR02Private
import OR02Reentry
import OR02Response
import OR02Rough
import OR02Scale
import OR02Smooth
import OR02SmoothSource
import OR02SmoothTools
import OR02Source
import OR02Static
import OR02Threshold
import OR02TwoPeriod
import OR02Types
import OR02TypesChecks
import OR02Wide
import OR02Yellott
import OR03Aligned
import OR03Combined
import OR03Compare
import OR03Count
import OR03ExtraDefs
import OR03ExtraGrid
import OR03ExtraGridOpt
import OR03ExtraGridPrice
import OR03ExtraLimit
import OR03ExtraLimitBellman
import OR03ExtraLimitCash
import OR03ExtraLimitPrice
import OR03ExtraPrice
import OR03ExtraRoot
import OR03Five
import OR03FloorDefs
import OR03FloorLaw
import OR03Grid
import OR03GridCollapse
import OR03GridFull
import OR03GridFullDefs
import OR03GridFullOpt
import OR03GridFullPrice
import OR03GridGumbel
import OR03GridSelect
import OR03Limit
import OR03LimitBellman
import OR03LimitCash
import OR03LimitCommon
import OR03LimitExpect
import OR03LimitFull
import OR03LimitLaw
import OR03LimitMesh
import OR03LimitPolicy
import OR03LimitPrice
import OR03LimitQuote
import OR03LimitRevenue
import OR03LimitSync
import OR03LimitTail
import OR03Main
import OR03Menu
import OR03Observed
import OR03Odds
import OR03Post
import OR03Raw
import OR03Receipts
import OR03Roots
import OR03Scalar
import OR03Spec
import OR03Three
import OR03ThreeGrid
import OR03Timing
import OR03TimingAfter
import OR03TimingBefore
import OR03TimingBounds
import OR03TimingCore
import OR03TimingDefs
import OR03TimingFixed
import OR03TimingProb
import OR03TimingStrict
import ProofCheck
import Typed
import Witness

/-! The full project audit. The importing file itself adds only this check. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let expected : List String := ["OR01", "OR01Arum", "OR01Checks", "OR01Continuum", "OR01Contraction", "OR01Defs", "OR01Family", "OR01Feasible", "OR01Four", "OR01Gauss", "OR01General", "OR01Main", "OR01Noise", "OR01Pair", "OR01Ratio", "OR01Sharp", "OR01Softmax", "OR01Three", "OR01Threshold", "OR01Two", "OR02", "OR02Audit", "OR02Book", "OR02Bridge", "OR02Chain", "OR02Character", "OR02Classification", "OR02Dynamic", "OR02Endogenous", "OR02Exist", "OR02Grid", "OR02GridDesign", "OR02GridMult", "OR02GridThm", "OR02GridTools", "OR02Gumbel", "OR02GumbelMean", "OR02Horizon", "OR02Interaction", "OR02Ladder", "OR02Law", "OR02Levels", "OR02Logit", "OR02Long", "OR02LongCrra", "OR02LongTools", "OR02Mixed", "OR02Noise", "OR02Odd", "OR02OddOrder", "OR02Order", "OR02Pair", "OR02Parity", "OR02Perpetual", "OR02Pool", "OR02Private", "OR02Reentry", "OR02Response", "OR02Rough", "OR02Scale", "OR02Smooth", "OR02SmoothSource", "OR02SmoothTools", "OR02Source", "OR02Static", "OR02Threshold", "OR02TwoPeriod", "OR02Types", "OR02TypesChecks", "OR02Wide", "OR02Yellott", "OR03Aligned", "OR03Combined", "OR03Compare", "OR03Count", "OR03ExtraDefs", "OR03ExtraGrid", "OR03ExtraGridOpt", "OR03ExtraGridPrice", "OR03ExtraLimit", "OR03ExtraLimitBellman", "OR03ExtraLimitCash", "OR03ExtraLimitPrice", "OR03ExtraPrice", "OR03ExtraRoot", "OR03Five", "OR03FloorDefs", "OR03FloorLaw", "OR03Grid", "OR03GridCollapse", "OR03GridFull", "OR03GridFullDefs", "OR03GridFullOpt", "OR03GridFullPrice", "OR03GridGumbel", "OR03GridSelect", "OR03Limit", "OR03LimitBellman", "OR03LimitCash", "OR03LimitCommon", "OR03LimitExpect", "OR03LimitFull", "OR03LimitLaw", "OR03LimitMesh", "OR03LimitPolicy", "OR03LimitPrice", "OR03LimitQuote", "OR03LimitRevenue", "OR03LimitSync", "OR03LimitTail", "OR03Main", "OR03Menu", "OR03Observed", "OR03Odds", "OR03Post", "OR03Raw", "OR03Receipts", "OR03Roots", "OR03Scalar", "OR03Spec", "OR03Three", "OR03ThreeGrid", "OR03Timing", "OR03TimingAfter", "OR03TimingBefore", "OR03TimingBounds", "OR03TimingCore", "OR03TimingDefs", "OR03TimingFixed", "OR03TimingProb", "OR03TimingStrict", "ProofCheck", "Typed", "Witness"]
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

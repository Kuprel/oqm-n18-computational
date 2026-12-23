import N18Main

/-! Axioms behind the main theorems. `native_decide` adds one axiom per use, so they are
counted here, and any axiom outside the two allowed kinds stops the audit. -/
open Lean Elab Command

#check @N18.one_bit_from_5035
#check @N18.question_iff_below_5035
#print N18.Quantum.ProjectiveOneBit
#print N18.Question

run_cmd do
  for root in [``N18.one_bit_from_5035, ``N18.question_iff_below_5035, ``N18.not_question_iff_5035_witness,
      ``N18.fifty_seven_hundredths_projective, ``N18.fifty_nine_hundredths_projective, ``N18.three_fifths_projective] do
    let ax ← liftCoreM (collectAxioms root)
    let isStd (a : Name) : Bool := a == ``propext || a == ``Classical.choice || a == ``Quot.sound
    let isNative (a : Name) : Bool := (a.toString.splitOn "._native.native_decide.ax_").length == 2
    let std := ax.filter isStd
    let native := ax.filter fun a => !isStd a && isNative a
    let other := ax.filter fun a => !isStd a && !isNative a
    unless other.isEmpty do throwError "{root}: unexpected axioms {other}"
    logInfo m!"{root}: {std.size} standard axioms, {native.size} native_decide checks, no others"

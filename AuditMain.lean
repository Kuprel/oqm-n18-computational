import N18Main

/-! Axioms behind the main theorems. `native_decide` adds one axiom per use, so they are
counted here. Each must have the name that `native_decide` gives and must say that a closed
decidable check is true. Any other axiom stops the audit. -/
open Lean Elab Command

#check @N18.one_bit_from_5035
#check @N18.question_iff_below_5035
#print N18.Quantum.ProjectiveOneBit
#print N18.Question

run_cmd do
  for root in [``N18.one_bit_from_5035, ``N18.question_iff_below_5035, ``N18.not_question_iff_5035_witness,
      ``N18.fifty_seven_hundredths_projective, ``N18.fifty_nine_hundredths_projective, ``N18.three_fifths_projective] do
    let mut std : Nat := 0
    let mut native : Nat := 0
    for a in ← liftCoreM (collectAxioms root) do
      if a == ``propext || a == ``Classical.choice || a == ``Quot.sound then std := std + 1
      else
        let info ← getConstInfo a
        let check := match info.type.eq? with
          | some (_, l, r) => l.isAppOfArity ``Decidable.decide 2 && r.isConstOf ``Bool.true
          | none => false
        let named := (a.toString.splitOn "._native.native_decide.ax_").length == 2
        unless named && check && info.levelParams.isEmpty do
          throwError "{root}: unexpected axiom {a} : {info.type}"
        native := native + 1
    logInfo m!"{root}: {std} standard axioms, {native} native_decide checks, no others"

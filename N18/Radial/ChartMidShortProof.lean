import N18.Radial.ChartMidShortLinear
import N18.Radial.ChartMidRollingProof

namespace N18.Radial.TinyNative.Delta.Quick.Incremental

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem refresh_eq (t : Vec) (U : Cells) (u : Values) :
    refresh t U u (fresh t U u) = fresh t U := by
  funext v
  simp only [refresh,fresh,entry,create,get_ofFn,reprice_eq]

theorem pay_eq (t : Vec) (U : Cells) (v : Values) :
    pay (fresh t U v) = cost t U v := by
  simp only [pay,fresh,entry,cost,create,get_ofFn,quote,optionCost]

theorem loop_eq (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) (y : Prices) :
    loop t U n c bs y (fresh t U) = Rolling.repeatStep t U n c bs y := by
  induction n generalizing c bs y with
  | zero => rfl
  | succ n ih =>
    simp only [loop,pay_eq,refresh_eq,Rolling.repeatStep,ih]

theorem runPeel_eq (t : Vec) (U : Cells) (n : Nat) (c : Values) (bs : List Clip) :
    runPeel t U n c bs = Quick.runPeel t U n c bs := by
  rw [← Rolling.runPeel_eq,runPeel,Rolling.runPeel,loop_eq]

theorem retainedClips_eq (x : Desk) (n : Nat) (bs : List Clip) :
    retainedClips x n bs = Quick.retainedClips x n bs :=
  runPeel_eq ..

end N18.Radial.TinyNative.Delta.Quick.Incremental

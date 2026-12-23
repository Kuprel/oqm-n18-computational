import N18.Radial.ChartFirstInlandHullPrice

namespace N18.Radial.TinyNative.Delta.Quick.Hull

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem value_eq (t : Vec) (v : Values) (a : Axis → ℚ) :
    value v (fund v) (Queue.weights t true v) (Queue.weights t false v)
      ((Queue.prices t true a).mergeSort Queue.prior,(Queue.prices t false a).mergeSort Queue.prior)
      (sheet t true a,sheet t false a) = min (optionCost t true v a) (optionCost t false v a) := by
  simp only [value,Queue.proposal_eq,dualPrice_eq,optionCost]
  split
  · next h => simp [h.1,h.2,dual]
  rfl

theorem prices_eq (t : Vec) (U : Cells) (v : Values) :
    prices t (Queue.lists t U) (book t U) v = cost t U v := by
  simp only [prices,Queue.lists,book,entry,create,get_ofFn,value_eq,cost]

theorem loop_eq (t : Vec) (U : Cells) (n : ℕ) (c : Values) (bs : List Clip) (y : Prices) :
    loop t (Queue.lists t U) (book t U) n c bs y = Rolling.repeatStep t U n c bs y := by
  induction n generalizing c bs y with
  | zero => rfl
  | succ n ih =>
    simp only [loop,prices_eq,Mark.advance_eq,Rolling.repeatStep,ih]

theorem runPeel_eq (t : Vec) (U : Cells) (n : ℕ) (c : Values) (bs : List Clip) :
    runPeel t U n c bs = Quick.runPeel t U n c bs := by
  rw [← Rolling.runPeel_eq,runPeel,Rolling.runPeel,loop_eq]

theorem retainedClips_eq (x : Desk) (n : ℕ) (bs : List Clip) :
    retainedClips x n bs = Quick.retainedClips x n bs :=
  runPeel_eq ..

end N18.Radial.TinyNative.Delta.Quick.Hull

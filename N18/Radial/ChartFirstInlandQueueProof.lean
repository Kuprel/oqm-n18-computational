import N18.Radial.ChartFirstInlandQueueOffer

namespace N18.Radial.TinyNative.Delta.Quick.Queue

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem alter_eq (t : Vec) (b : Bool) (v : Values) (a : Axis → ℚ)
    (u : Values) :
    alter t b v a (Incremental.quote t b u a) (Incremental.changes u v) (proposal t b v a) =
      Incremental.quote t b v a := by
  rw [← Incremental.reprice_eq t b u v a]
  by_cases h : proposal t b v a = 0
  · have e : Incremental.coefficient t b a 0 = fun j => max 0 (a j) := by
      funext j
      simp [Incremental.coefficient]
    simp [alter,Incremental.reprice,h,e]
  · simp [alter,Incremental.reprice,h]

theorem row_eq (t : Vec) (u v : Values) (a : Axis → ℚ) :
    row t v a (Incremental.quote t true u a,Incremental.quote t false u a)
      (Incremental.changes u v) (weights t true v) (weights t false v)
      ((prices t true a).mergeSort prior,(prices t false a).mergeSort prior) =
    (Incremental.quote t true v a,Incremental.quote t false v a) := by
  simp only [row,proposal_eq,alter_eq]
  split
  · next h => simp [Incremental.quote,h.1,h.2,dual]
  rfl

theorem refresh_eq (t : Vec) (U : Cells) (u : Values) :
    refresh t U (lists t U) u (Incremental.fresh t U u) = Incremental.fresh t U := by
  funext v
  simp only [refresh,Incremental.fresh,lists,entry,create,get_ofFn,row_eq]

theorem loop_eq (t : Vec) (U : Cells) (n : ℕ) (c : Values) (bs : List Clip) (y : Prices) :
    loop t U (lists t U) n c bs y (Incremental.fresh t U) = Rolling.repeatStep t U n c bs y := by
  induction n generalizing c bs y with
  | zero => rfl
  | succ n ih =>
    simp only [loop,Incremental.pay_eq,refresh_eq,Mark.advance_eq,Rolling.repeatStep,ih]

theorem retainedClips_eq (x : Desk) (n : ℕ) (bs : List Clip) :
    retainedClips x n bs = Quick.retainedClips x n bs := by
  change runPeel x.t x.kernel n (seed x.c) bs = Quick.runPeel x.t x.kernel n (seed x.c) bs
  rw [← Rolling.runPeel_eq,runPeel,Rolling.runPeel,loop_eq]

end N18.Radial.TinyNative.Delta.Quick.Queue

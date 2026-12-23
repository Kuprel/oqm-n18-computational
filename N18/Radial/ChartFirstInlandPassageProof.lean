import N18.Radial.ChartFirstInlandPassageGroup

namespace N18.Radial.TinyNative.Delta.Quick.Passage

set_option maxHeartbeats 500000
set_option maxRecDepth 8192

theorem runStage_eq (t : Vec) (L : Queue.Lists) (S : Hull.Ledger)
    (n : ℕ) (c : Values) (xs : List Section) (y q : Prices) (hx : Valid q xs) :
    runStage t L S n c xs y q = Hull.loop t L S n c (flatten xs) y := by
  induction n generalizing c xs y q with
  | zero => rfl
  | succ n ih =>
    rw [runStage,Hull.loop]
    split
    · next hp =>
      obtain ⟨hv,hb,hm⟩ := advance_eq hp hx y
      rw [ih _ _ _ _ hv,hb,hm]
    rw [ih _ _ _ _ (valid_group _ _),flatten_group]

theorem enter_eq (t : Vec) (L : Queue.Lists) (S : Hull.Ledger) (delay : ℕ)
    (n : ℕ) (c : Values) (bs : List Clip) (y : Prices) :
    enter t L S delay n c bs y = Hull.loop t L S n c bs y := by
  induction n generalizing c bs y with
  | zero => rfl
  | succ n ih =>
    rw [enter,Hull.loop]
    split
    · rw [runStage_eq _ _ _ _ _ _ _ _ (valid_group _ _),flatten_group]
    rw [ih]

theorem runPeel_eq (t : Vec) (U : Cells) (n : ℕ) (c : Values) (bs : List Clip) :
    runPeel t U n c bs = Quick.runPeel t U n c bs := by
  rw [← Hull.runPeel_eq,runPeel,Hull.runPeel,enter_eq]

theorem retainedClips_eq (x : Desk) (n : ℕ) (bs : List Clip) :
    retainedClips x n bs = Quick.retainedClips x n bs :=
  runPeel_eq ..

end N18.Radial.TinyNative.Delta.Quick.Passage

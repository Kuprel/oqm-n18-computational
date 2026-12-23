import N18.Radial.ChartMidSignal
import N18.Radial.ChartMidTillRunProof

namespace N18.Radial.Fast.Refine.Latitude.Signal
open Till (Panel Note scores)

theorem neg_eq (q : Panel) (i : Bool) :
    neg q i = decide ((scores q i).minimum < 0) := by
  apply Bool.eq_iff_iff.mpr
  cases i <;> simp [neg,negative,scores,Scores.minimum,or_assoc]

theorem pos_eq (q : Panel) (i : Bool) :
    pos q i = decide (0 < (scores q i).maximum) := by
  apply Bool.eq_iff_iff.mpr
  cases i <;> simp [pos,positive,scores,Scores.maximum,or_assoc]

theorem axis_eq (q : Panel) : axis q (neg q false) (neg q true) = Till.cut q := by
  simp only [axis,Till.cut,Scores.cutting,Scores.mixed,neg_eq,pos_eq,Bool.false_and,
    Bool.false_eq_true,↓reduceIte]
  rfl

theorem pick_eq (w : Two ℤ) (d : Floor) (q : Panel) (xs : List Note) :
    pick w d q (!(neg q false)) (!(neg q true)) xs = Till.pick w d q xs := by
  have t (i : Bool) : (!(neg q i)) = decide (0 ≤ (scores q i).minimum) := by
    apply Bool.eq_iff_iff.mpr
    simp [neg_eq]
  rw [t,t]
  rfl

theorem cover_eq (n : ℕ) (t : Terrace.Tree) (a : Bool) (q : Panel) (xs : List Note) :
    cover n t a q xs = Till.cover n t a q xs := by
  induction n generalizing t q xs with
  | zero => cases t <;> exact pick_eq _ _ _ _
  | succ n ih =>
    cases t with
    | leaf => exact pick_eq _ _ _ _
    | fork =>
      rw [cover,Till.cover]
      simp only [axis_eq]
      cases Till.cut q <;> simp only [pick_eq,ih]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem collect_eq (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :
    collect T Z H = Till.collect T Z H := by
  simp only [collect,Till.collect,cover_eq]

theorem run_eq (D : Board (fun i => r i+1) (c+1)) :
    run (Depot.board (r:=r) (c:=c) D) D = Joint.run (r:=r) (c:=c) D := by
  rw [← Till.run_eq]
  funext dy X H depth fuel R M
  unfold run Till.run
  dsimp only
  rw [collect_eq]

end N18.Radial.Fast.Refine.Latitude.Signal

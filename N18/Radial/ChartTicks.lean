import N18.Radial.ChartRemainder

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Circle
open Real

def scale : ℤ := 144115188075855872

def pi57 : ℤ := 452751216129820177

def val (n : ℤ) : ℚ := n / (scale:ℚ)

def captures (n d : ℤ) (x : ℝ) :=
  (n:ℝ)-d ≤ x*scale ∧ x*scale ≤ (n:ℝ)+d

theorem captures.enclose {n d : ℤ} {x : ℝ} (h : captures n d x) :
    (Interval.pad n d).Holds x := by
  apply Interval.pad_ok
  simpa [captures,scale] using h

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem pi_ok : captures pi57 1 π := by
  norm_num [captures,scale,pi57]
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

def valid (a : ℤ) (z : ℚ) : Bool :=
  if z = 1 then decide (a = 226375608064910088)
  else
    let l := val (a-1)
    let u := val (a+1)
    decide (0 ≤ z ∧ z ≤ 1 ∧ -1 ≤ l ∧ u ≤ 3/2 ∧
      (approx l).2 + tolerance ≤ z ∧ z ≤ (approx u).2 - tolerance)

theorem interior {x : ℚ} (h : |x| ≤ 3/2) : (x:ℝ) ∈ Icc (-(π/2)) (π/2) := by
  have e : |(x:ℝ)| ≤ 3/2 := by
    have g := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at g
    exact g
  exact abs_le.mp (e.trans (by linarith [pi_gt_three]))

theorem valid_ok {a : ℤ} {z : ℚ} (h : valid a z = true) : captures a 1 (arcsin z) := by
  unfold valid at h
  split at h
  · next hz =>
    have ha := of_decide_eq_true h
    rw [hz,ha,Rat.cast_one,arcsin_one]
    norm_num [captures,scale]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
  · obtain ⟨hz,hz',hl,hu,ha,hb⟩ := of_decide_eq_true h
    have hs : val (a-1) ≤ val (a+1) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) (by norm_num [scale])
    have l := abs_le.mpr (And.intro (show -(3/2:ℚ) ≤ val (a-1) by linarith only [hl]) (hs.trans hu))
    have u := abs_le.mpr (And.intro (show -(3/2:ℚ) ≤ val (a+1) by linarith only [hl,hs]) hu)
    have k : (z:ℝ) ∈ Icc (-1:ℝ) 1 :=
      ⟨by exact_mod_cast (show (-1:ℚ) ≤ z by linarith),by exact_mod_cast hz'⟩
    have lo := (le_arcsin_iff_sin_le (interior l) k).mpr (by
      have m : ((approx (val (a-1))).2:ℝ) + tolerance ≤ z := by exact_mod_cast ha
      linarith only [(abs_le.mp (sin_ok (l.trans (by norm_num)))).2,m])
    have hi := (arcsin_le_iff_le_sin k (interior u)).mpr (by
      have m : (z:ℝ) ≤ ((approx (val (a+1))).2:ℝ) - tolerance := by exact_mod_cast hb
      linarith only [(abs_le.mp (sin_ok (u.trans (by norm_num)))).1,m])
    unfold val at lo hi
    push_cast at lo hi
    unfold captures
    rw [Int.cast_one]
    exact ⟨(div_le_iff₀ scale_pos).mp lo,(le_div_iff₀ scale_pos).mp hi⟩

end Chart.Fixed.Circle
end
end N18.Interpolation.LabelLaw.Ball

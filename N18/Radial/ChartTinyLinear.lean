import N18.Radial.ChartTinySchedule
import N18.Radial.ChartHeights

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

abbrev KeyId := Fin 22
abbrev Vector := KeyId → ℚ

def line (a b t : ℝ) := (1-t)*a + t*b

theorem line_le {a b c d t : ℝ} (ht : t ∈ Icc 0 1)
    (ha : a ≤ c) (hb : b ≤ d) : line a b t ≤ line c d t :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

theorem line_bound {a b c t : ℝ} (ht : t ∈ Icc 0 1)
    (ha : a ≤ c) (hb : b ≤ c) : line a b t ≤ c :=
  (line_le ht ha hb).trans_eq (by unfold line; ring)

theorem line_lt {a b c d t : ℝ} (ht : t ∈ Ioo 0 1)
    (ha : a ≤ c) (hb : b ≤ d) (h : a < c ∨ b < d) : line a b t < line c d t := by
  rcases h with h|h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb ht.1.le)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2.le))
      (mul_lt_mul_of_pos_left h ht.1)

def rise (a b z : ℚ) :=
  if a = b then 1-a else (max (z-a) 0 - max (z-b) 0)/(b-a)

def height (s b : Bool) (z : ℚ) : Vector := fun i =>
  let k := catalogue i
  if (s,b) = (k.straight,k.positive) then rise k.l k.m z - rise k.m k.r z else 0

def apart (l u a : ℚ) : Bool := decide (u ≤ a ∨ a ≤ l)

def aligned (s b : Bool) (l u : ℚ) : Bool :=
  (List.finRange 22).all fun i =>
    let k := catalogue i
    if (s,b) = (k.straight,k.positive) then apart l u k.l && apart l u k.m && apart l u k.r
    else true

theorem rise_eq (a b z : ℚ) : (rise a b z : ℝ) = Hats.rise a b z := by
  unfold rise Hats.rise Hats.ramp
  split <;> rename_i e
  · simp only [e,if_true,Rat.cast_sub,Rat.cast_one]
  · rw [if_neg (by exact_mod_cast e)]
    push_cast
    rfl

theorem height_eq (s b : Bool) (z : ℚ) (i : KeyId) :
    (height s b z i : ℝ) = Bank.hat i s b z := by
  unfold height Bank.hat
  dsimp only
  split <;> simp [rise_eq,Hats.hat]

theorem height_nn (s b : Bool) (z : ℚ) (i : KeyId) : 0 ≤ height s b z i := by
  suffices h : (0:ℝ) ≤ (height s b z i:ℝ) by exact_mod_cast h
  rw [height_eq]
  unfold Bank.hat
  dsimp only
  split
  · exact (Hats.hat_range ((catalogue i).node.knots (node_valid i)) _).1
  exact le_rfl

theorem ramp_line {l u a : ℚ} {t : ℝ} (ht : t ∈ Icc 0 1) (hl : l ≤ u)
    (ha : apart l u a = true) :
    Hats.ramp a (line l u t) = line (Hats.ramp a l) (Hats.ramp a u) t := by
  unfold Hats.ramp
  have le : (l:ℝ) ≤ u := by exact_mod_cast hl
  rcases of_decide_eq_true ha with h|h
  · have he : (u:ℝ) ≤ a := by exact_mod_cast h
    rw [max_eq_right (sub_nonpos.mpr (line_bound ht (le.trans he) he)),
      max_eq_right (sub_nonpos.mpr (le.trans he)),max_eq_right (sub_nonpos.mpr he)]
    simp [line]
  · have he : (a:ℝ) ≤ l := by exact_mod_cast h
    have h₀ : (a:ℝ) ≤ line l u t :=
      le_trans (show (a:ℝ) ≤ line a a t by unfold line; apply le_of_eq; ring) (line_le ht he (he.trans le))
    rw [max_eq_left (sub_nonneg.mpr h₀),max_eq_left (sub_nonneg.mpr he),
      max_eq_left (sub_nonneg.mpr (he.trans le))]
    unfold line
    ring

theorem rise_line {l u a b : ℚ} {t : ℝ} (ht : t ∈ Icc 0 1) (hl : l ≤ u)
    (ha : apart l u a = true) (hb : apart l u b = true) :
    Hats.rise a b (line l u t) = line (Hats.rise a b l) (Hats.rise a b u) t := by
  unfold Hats.rise
  split
  · unfold line; ring
  rw [ramp_line ht hl ha,ramp_line ht hl hb]
  unfold line
  ring

theorem hat_line {s b : Bool} {l u : ℚ} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hl : l ≤ u) (h : aligned s b l u = true) (i : KeyId) :
    Bank.hat i s b (line l u t) = line (height s b l i) (height s b u i) t := by
  have h₁ := List.all_eq_true.mp h i (List.mem_finRange i)
  rw [height_eq,height_eq]
  unfold Bank.hat
  dsimp only at h₁ ⊢
  split
  · rename_i e
    rw [if_pos e,Bool.and_eq_true,Bool.and_eq_true] at h₁
    unfold Hats.hat
    rw [rise_line ht hl h₁.1.1 h₁.1.2,rise_line ht hl h₁.1.2 h₁.2]
    unfold line
    ring
  simp [line]

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

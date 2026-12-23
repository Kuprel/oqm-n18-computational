import N18.Radial.ChartMidExpansion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Cosine
open Real Power

def size : P → ℚ
  | [] => 0
  | a::p => |a| + size p

def price (p : P) := size (expand p)

theorem series_bound (t : ℝ) (j : ℤ) (p : P) :
    |series t j p| ≤ (size p:ℝ) := by
  induction p generalizing j with
  | nil => simp [series,size]
  | cons a p ih =>
    rw [series,size,Rat.cast_add,Rat.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) (ih _)

theorem bounded (p : P) {x : ℝ} (hx : |x| ≤ 1) :
    |Power.val x p| ≤ (price p:ℝ) := by
  have h := series_bound (arccos x) 0 (expand p)
  rw [expanded,cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2] at h
  exact h

open Box
def short (v : Three) : Bool :=
  decide (v.base.length ≤ 81 ∧ v.lat.length ≤ 80 ∧ v.axis.length ≤ 81 ∧
    price v.base + price v.lat + price v.axis ≤ 4)

theorem short_spec {v : Three} (h : short v) (c t : ℝ) (a : Bool) :
    BiSpec 80 (fun x y => v.eval (coord c t a x y) (sin x) (axial c t a)) := by
  obtain ⟨p,q,r,_⟩ := of_decide_eq_true h
  have u := BiSpec.proj c t a
  exact ((u.eval v.base p).sum (BiSpec.sin_x.mul (u.eval (n:=79) v.lat q))).sum
    ((u.eval v.axis r).times _)

theorem short_eval {v : Three} (h : short v) {x z u : ℝ}
    (hx : |x| ≤ 1) (hz : |z| ≤ 1) (hu : |u| ≤ 1) :
    |v.eval x z u| ≤ 4 := by
  obtain ⟨_,_,_,hs⟩ := of_decide_eq_true h
  unfold Three.eval
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (bounded v.base hx) ?_)) ?_)).trans
      (by exact_mod_cast hs : (price v.base:ℝ) + price v.lat + price v.axis ≤ 4)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (bounded _ hx)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (bounded _ hx)

end Cosine

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

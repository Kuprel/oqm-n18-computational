import N18.Radial.ChartMidSweep
import N18.Radial.ChartMidIntercept

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

variable {k : ℕ} {u : V k} {a : V (k+1)} {N : ℝ}

def Ranged (a : V (k+1)) (N : ℝ) :=
  |a 0| ≤ N ∧ normSq (tail a) ≤ (N-|a 0|)^2

theorem dot_abs (hu : normSq u ≤ 1) (v : V k) :
    |Shells.inner v u| ≤ sqrt (normSq v) := by
  rw [inner_comm,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((dot_sq u v).trans
    (mul_le_of_le_one_left (normSq_nonneg _) hu))

theorem Ranged.eval (h : Ranged a N) (hu : normSq u ≤ 1) :
    |Shells.inner a (head 1 u)| ≤ N := by
  rw [head_dot,mul_one]
  refine (abs_add_le _ _).trans ?_
  exact add_le_of_le_sub_left ((dot_abs hu _).trans
    ((Real.sqrt_le_iff).mpr ⟨sub_nonneg.mpr h.1,h.2⟩))

namespace Strip
variable (L : Strip)

/-- Eight active rows of the signed affine map. -/
def affine (dual : Bool) (B : Rect 88 (k+1)) : Rect 8 (k+1) :=
  fun i => if dual then -B (L.slot i) else B (L.slot i)

theorem affine_act (dual : Bool) (B : Rect 88 (k+1)) (u : V k) :
    tail (L.restrictVec (signedPoint dual (act (augment dual B) (head 1 u)))) =
      act (L.affine dual B) (head 1 u) := by
  funext i
  cases dual <;>
    simp [tail,restrictVec,embed,act,affine,signedPoint,augment,Shells.inner]

theorem locate {dual : Bool} {B : Rect 88 (k+1)} {p : V 89} (h : p ∈ points dual B) :
    ∃ u : V k, normSq u ≤ 1 ∧ tail (L.restrictVec p) = act (L.affine dual B) (head 1 u) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u,hu,L.affine_act dual B u⟩

theorem local_l1 (p : V 89) (h : p 0 = -1) :
    l1 (L.restrictVec p) = 1 + l1 (tail (L.restrictVec p)) := by
  rw [l1,Fin.sum_univ_succ]
  simp [l1,tail,restrictVec,embed,h]

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

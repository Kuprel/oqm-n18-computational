import N18.Radial.ChartLatitudeFluxCoverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

def fullCover (P : PatchBox) (n : ℕ) (A : ℕ → FareRow) :=
  decide (P.large < 1) && (List.range (n+1)).all fun j => (A j).supports P n j

/-- The charge for an entire rectangle, maximising along each track segment. -/
def costAt (P : PatchBox) (n : ℕ) (A : ℕ → FareRow) (b : Bool) (i : Axis) :=
  (2/((n+1:ℕ):ℚ)/(1-P.large^2)) *
    ((List.range (n+1)).map fun j => max 0 ((A j).fees b i)).sum

theorem factor_le {P : PatchBox} {T : Tilt} (h : P.contains T)
    (e : P.large < 1) (n : ℕ) :
    2/((n+1:ℕ):ℝ)/(1-T.c^2) ≤ 2/((n+1:ℕ):ℝ)/(1-(P.large:ℝ)^2) := by
  have a := T.bias.1
  have b := h.2.2
  have c : (P.large:ℝ) < 1 := by exact_mod_cast e
  exact div_le_div_of_nonneg_left (by positivity) (by nlinarith)
    (sub_le_sub_left (by nlinarith) _)

theorem list_range (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem billed {P : PatchBox} {T : Tilt} {n : ℕ} {A : ℕ → FareRow}
    (h : P.contains T) (ht : T.t < 1) (hc : fullCover P n A = true)
    (hv : ∀ j < n+1, (A j).valid) (b : Bool) :
    FreeBound T (corner b) (fun i => (costAt P n A b i : ℝ)) := by
  rw [fullCover, Bool.and_eq_true] at hc
  obtain ⟨hu,hs⟩ := hc
  refine Travel.bound (n:=n) (v:=fun j i => max 0 (((A j).fees b i):ℝ)) ht ?_ ?_
  · intro j hj
    have hq := List.all_eq_true.mp hs j (List.mem_range.mpr hj)
    exact ((FareRow.at_part (hv j hj) h hq b).widen fun _ => le_max_right _ _)
  · intro i
    rw [costAt, list_range]
    have f := factor_le h (of_decide_eq_true hu) n
    push_cast at f ⊢
    exact mul_le_mul_of_nonneg_right f
      (sum_nonneg (fun _ _ => le_max_left _ _))

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

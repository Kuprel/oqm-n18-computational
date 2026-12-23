import N18.Radial.ChartTinyArchRiseTotal
import N18.Radial.ChartTinyArchRiseAssign

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Column TinyNative.Delta.Rank Finset TinyNative.Delta.Curve
variable {vq : ℚ} {D A : Set Table} {d : Table → ℝ} {bs : List Block} {w c : Values}

variable {K : Bank.Rates} {U : Cells} {p : Values}

theorem schur_price (hq : 0 < vq)
    (g : Cover d D (lengthen vq bs)) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ t ∂tableLaw.restrict A, t ∈ D)
    (hc : ∀ i, 0 ≤ vector c i) (hk : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, 0 < vector (Reserve.charges c bs w) i)
    (hp : ∀ i, 0 < vector p i)
    (hs : ∀ i j, K i j = K j i)
    (row : ∀ i, quote K (fun j => vector p j * vector (Reserve.charges c bs w) j) i ≤
      vector p i * vector w i) :
    quadratic K (Credit.residual (normalized vq A) (vector c)) ≤
      2*(∫ x in A, d x ∂tableLaw)/vq := by
  let r := Reserve.charges c bs w
  let a := shareBy vq d A w
  let n := Credit.residual (normalized vq A) (vector c)
  have hsq (i : Axis) : n i ^ 2 ≤ vector r i * a i := Rise.assign_bound hq g hw hd hi sub hc hr i
  have hn (i : Axis) : 0 ≤ a i := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hsq i)) (hr i)
  have hrow (i : Axis) : (∑ j, K i j * ((vector r j / vector w j) * (vector p j * vector w j))) ≤
      vector p i * vector w i := by
    convert row i using 1
    refine sum_congr rfl fun j _ => ?_
    field_simp [(hw j).ne']
    exact mul_right_comm _ _ _
  have hsq' (i : Axis) : n i ^ 2 ≤ (vector r i / vector w i)*(vector w i*a i) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (hw i).ne']
    exact hsq i
  refine (Schur.weighted hk hs (fun i => mul_pos (hp i) (hw i))
    (fun i => div_nonneg (hr i).le (hw i).le)
    (fun i => mul_nonneg (hw i).le (hn i)) hsq' hrow).trans ?_
  exact Rise.total hq g hw hd hi sub

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

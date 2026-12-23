import N18.Radial.ChartTinyArchFees
import N18.Radial.ChartTinyPaired

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Cap (mid twin swap)

def portion (w : Axis → ℝ) (d : Table → ℝ) (i : Axis) (x : Table) :=
  (share w d i x + share w d (swap i) x)/2

def balance (w : Axis → ℝ) (d : Table → ℝ) (i : Axis) (a : ℝ) (x : Table) :=
  a * mid i x - portion w d i x

variable {w p r : Axis → ℝ} {d : Table → ℝ} {A B : Set Table} {K : Rates}

theorem portion_int (hw : ∀ i, 0 < w i) (hd : Measurable d) (hi : Integrable d tableLaw)
    (i : Axis) : Integrable (portion w d i) tableLaw :=
  ((share_int hw hd hi _).add (share_int hw hd hi _)).div_const _

theorem portion_sum (hu : ∀ i, w (swap i) = w i) (hp : ∀ i, 0 < p i)
    {x : Table} (hd : 0 ≤ d x) :
    (∑ i, (p i * w i) * (portion w d i x / p i)) ≤ d x := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
    ((Cap.sum_twin hu (fun i => share w d i x)).trans_le (share_sum _ hd))
  intro i _
  change (p i*w i)*(portion w d i x/p i) = w i * portion w d i x
  field_simp [(hp i).ne']

theorem balance_le (hw : ∀ i, 0 < w i) {i : Axis} {x : Table} {a c H : ℝ}
    (hx : mid i x ≤ H) (hd : c * bill mark w x ≤ d x) :
    balance w d i a x ≤ H * max 0 (a-c) := by
  have h := share_floor (i := i) hw hd
  have g := share_floor (i := swap i) hw hd
  have f := mul_le_mul (le_max_right 0 (a-c)) hx (Cap.mid_nn _ _) (le_max_left _ _)
  unfold balance mid portion
  unfold mid at f
  linarith only [h,g,f]

theorem obstruction (ha : Obstruction K d A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (hw : ∀ i, 0 < w i) (he : ∀ i, w (swap i) = w i)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (row : ∀ i, quote K (fun j => p j * r j) i ≤ p i * w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ B) (hn : ∀ x ∈ B, 0 ≤ d x)
    (test : ∀ i (a : ℝ), Major B (balance w d i a) (r i*a^2/2)) : False := by
  let g (i : Axis) (x : Table) := portion w d i x / p i
  have ig (i : Axis) : Integrable (g i) tableLaw := (portion_int hw hd hi i).div_const _
  refine Cap.paired ha hu hk hs (fun i => mul_pos (hp i) (hw i)) (fun i => mul_pos (hp i) (hr i))
    row (fun i => le_refl (twin (masses A) i)) ig hi ?_ ?_
  · filter_upwards [sub] with x hx
    exact portion_sum he hp (hn x hx)
  intro i a _ _
  have h := (test i (a*p i)).integral (((Cap.mid_int _).const_mul _).sub
    (portion_int hw hd hi _)).integrableOn sub
  simp only [balance] at h
  rw [integral_sub ((Cap.mid_int _).const_mul _).integrableOn
    (portion_int hw hd hi _).integrableOn,integral_const_mul,Cap.mid_total] at h
  unfold g
  rw [integral_div]
  have l {a p u d r : ℝ} (hp : 0 < p) (h : a*p*u-d ≤ r*(a*p)^2/2) :
      2*(a*u-d/p) ≤ p*r*a^2 := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [h]
  exact l (hp i) h

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

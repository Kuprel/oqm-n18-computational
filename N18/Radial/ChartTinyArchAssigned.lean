import N18.Radial.ChartTinyArchCombine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

open Finset
variable {D A : Set Table} {d : Table → ℝ} {bs : List Block} {w : Values}

def assigned (d : Table → ℝ) (A : Set Table) (w : Values) (i : Axis) :=
  2 * ∫ x in A, portion (vector w) d i x ∂tableLaw

theorem supported (g : Cover d D bs) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ D) (i : Axis) (a : ℝ) (_ : 0 ≤ a) :
    2*a*Cap.twin (masses A) i - assigned d A w i ≤ fee a (events (bids bs w) i) := by
  have h := (g.gain hw i a).integral (((Cap.mid_int _).const_mul _).sub
    (portion_int hw hd hi _)).integrableOn sub
  simp only [balance] at h
  rw [integral_sub ((Cap.mid_int _).const_mul _).integrableOn
    (portion_int hw hd hi _).integrableOn,integral_const_mul,Cap.mid_total] at h
  unfold assigned
  linarith only [h]

theorem assigned_total (g : Cover d D bs) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ D) :
    (∑ i, vector w i * assigned d A w i) ≤ 2*(∫ x in A, d x ∂tableLaw) := by
  let a (i : Axis) (x : Table) := vector w i * portion (vector w) d i x
  have hm (i : Axis) (_ : i ∈ (univ : Finset Axis)) :
      Integrable (a i) (tableLaw.restrict A) :=
    ((portion_int hw hd hi i).const_mul _).integrableOn
  have h : ∀ᵐ x ∂tableLaw.restrict A, (∑ i, a i x) ≤ d x := by
    filter_upwards [sub] with x hx
    simpa only [a,one_mul,div_one] using
      portion_sum (symm w) (p := fun _ => 1) (fun _ => one_pos) (g.nonneg x hx)
  have hz := integral_mono_ae (integrable_finsetSum _ hm) hi.integrableOn h
  rw [integral_finsetSum _ hm] at hz
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [assigned,mul_left_comm]
  simp only [a,integral_const_mul]

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

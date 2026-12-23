import N18.Radial.ChartTinyArchRemainder

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

open Finset

def residual (m u : Axis → ℝ) (i : Axis) := max 0 (m i - u i)

variable {K : Bank.Rates} {U : Cells}

theorem saved (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {m u : Axis → ℝ} (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, 0 ≤ u i) :
    quadratic K m ≤ quadratic K (residual m u) + 2 * ∑ i, quote K u i * m i := by
  let n := residual m u
  let a := m - n
  have g (i : Axis) : 0 ≤ n i := le_max_left ..
  have h (i : Axis) : 0 ≤ a i := sub_nonneg.mpr
    (max_le (hm i) (sub_le_self _ (hu i)))
  have l (i : Axis) : a i ≤ u i := sub_le_comm.mp (le_max_right 0 (m i - u i))
  have e : n+a = m := add_sub_cancel _ _
  have t := quadratic_add hs n a
  rw [e] at t
  rw [t,quadratic_quote K a]
  change _ ≤ quadratic K n + _
  rw [mul_sum,mul_sum,add_assoc]
  refine add_le_add le_rfl ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have vl : 0 ≤ quote K a i := sum_nonneg fun j _ => mul_nonneg (hk i j) (h j)
  have vm := mul_le_mul_of_nonneg_right (quote_mono hk l i) (hm i)
  have va := mul_nonneg vl (h i)
  simp only [a,Pi.sub_apply] at va vm ⊢
  linarith only [va,vm]

theorem damaged {d : Table → ℝ} {A : Set Table} {u : Values}
    (ha : Obstruction K d A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (hf : Fits U K) (hi : Integrable d tableLaw)
    (h : ∀ i, 0 ≤ vector u i) :
    2*(∫ x in A, remainder (contract U u) d x ∂tableLaw) <
      quadratic K (residual (Cap.twin (masses A)) (vector u)) := by
  have hg : ∀ i, 0 ≤ Cap.twin (masses A) i :=
    fun i => by rw [← Cap.mid_total]; exact integral_nonneg (Cap.mid_nn i)
  have e := ha.bad
  rw [← Cap.twin_quad hu hs] at e
  have hb := e.trans_le (saved hk hs hg h)
  have he : (∑ i, quote K (vector u) i * Cap.twin (masses A) i) =
      ∫ x in A, bill mark (vector (contract U u)) x ∂tableLaw := by
    simp_rw [← quote_eq hu hs hf]
    rw [Cap.sum_twin (symm _),bill_integral mark_int]
    rfl
  rw [he] at hb
  unfold remainder
  rw [integral_sub hi.integrableOn (bill_int mark_int _).integrableOn]
  linarith only [hb]

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

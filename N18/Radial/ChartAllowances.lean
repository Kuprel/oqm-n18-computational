import N18.Radial.ChartRate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


def small (U : Hessian) := (∑ i, U i i)/8
def large (U : Hessian) := (∑ i, charge U i)/2

theorem small_unfold (U : Hessian) :
    small U = (U (false,false) (false,false)+U (false,true) (false,true)+
      U (true,false) (true,false)+U (true,true) (true,true))/8 := by
  simp only [small,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem small_le_large {U : Hessian} (hn : ∀ i j, 0 ≤ U i j) : small U ≤ large U := by
  have e : (∑ i, U i i) ≤ ∑ i, charge U i := by
    apply sum_le_sum
    intro i _
    have h := single_le_sum (s := univ) (f := fun j => (U i j+U j i)/2)
      (fun _ _ => div_nonneg (add_nonneg (hn _ _) (hn _ _)) two_pos.le) (mem_univ i)
    unfold charge
    exact le_trans (by linarith only) h
  unfold small large
  linarith only [e,show 0 ≤ ∑ i, U i i from sum_nonneg fun i _ => hn i i]

theorem small_mono {U V : Hessian} (h : U ≤ V) : small U ≤ small V :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i i) (by norm_num)

theorem large_mono {U V : Hessian} (h : U ≤ V) : large U ≤ large V :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    div_le_div_of_nonneg_right (add_le_add (h _ _) (h _ _)) two_pos.le) two_pos.le

variable (U : Four → Hessian)

def common : Hessian := fun i j => Finset.univ.inf' univ_nonempty fun k => U k i j

theorem common_le (k : Four) : common U ≤ U k :=
  fun i j => Finset.inf'_le (fun a => U a i j) (mem_univ k)

theorem le_common {i j : Pair} {x : ℝ} (h : ∀ k, x ≤ U k i j) : x ≤ common U i j :=
  Finset.le_inf' univ_nonempty (fun k => U k i j) (fun k _ => h k)

theorem enclosure_common {H : Hessian} (h : ∀ k, enclosure (U k) H) :
    enclosure (common U) H :=
  ⟨fun i => neg_le.mp (le_common U fun k => neg_le.mp ((h k).1 i)),
   fun i j e => le_common U fun k => (h k).2 i j e⟩

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

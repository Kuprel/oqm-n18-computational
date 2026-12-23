import N18.Radial.ChartTinyArchRiseBase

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

open Cap (twin swap)
variable {v : ℚ} {d : Table → ℝ} {A : Set Table} {K : Bank.Rates} {U : Cells} {c : Values}

theorem seed_ok (hv : 1 ≤ v) (ha : Obstruction K d A) : Limit v A (seed Wing.capacity) := by
  intro i
  have ht : 0 ≤ twin (masses A) i := by rw [← Cap.mid_total]; exact integral_nonneg (Cap.mid_nn i)
  exact (div_le_self ht (by exact_mod_cast hv : (1:ℝ) ≤ v)).trans (Arch.seed_ok ha i)

theorem dual_ok (hv : 1 ≤ v) (ha : Obstruction K d A) (hu : Cap.symm K) (h : Fits U K)
    (hc : Limit v A c) (b : Bool) (i : Axis) (p : ℚ) :
    quote K (masses A) i / v ≤ (TinyNative.Delta.dual Pole.tariff b c (U i) p:ℝ) := by
  let q := max 0 p
  have hs : (∑ j : Axis, sizeFee b j.1 * twin (masses A) j) ≤ sizeLimit b :=
    (Cap.sum_twin (f := fun j => sizeFee b j.1) (fun _ => rfl) (masses A)).trans_le (ha.size_cut b)
  have hn (j : Axis) : 0 ≤ twin (masses A) j := by
    rw [← Cap.mid_total]; exact integral_nonneg (Cap.mid_nn j)
  have hv₀ : (0:ℝ) < v := by exact_mod_cast (show 0 < v from zero_lt_one.trans_le hv)
  have hv₁ : (1:ℝ) ≤ v := by exact_mod_cast hv
  have bound : (∑ j : Axis, sizeFee b j.1 * (twin (masses A) j / v)) ≤ sizeLimit b := by
    simp only [← mul_div_assoc,← Finset.sum_div]
    refine (div_le_iff₀ hv₀).mpr (hs.trans ?_)
    exact le_mul_of_one_le_right (by cases b <;> norm_num [sizeLimit]) hv₁
  have hv := knapsack bound (fun j => div_nonneg (hn j) hv₀.le) hc (p := (q:ℝ)) (by exact_mod_cast (le_max_left (0:ℚ) p)) (K i)
  rw [← Cap.twin_quote hu,quote,Finset.sum_div]
  simp only [mul_div_assoc]
  refine hv.trans (le_of_eq ?_)
  rw [TinyNative.Delta.dual,Native.sum_eq,Rat.cast_add,Rat.cast_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
  · cases b <;> simp [q,sizeLimit,quota]
  intro j _
  unfold vector
  dsimp only
  split
  · next e => simp [e]
  push_cast
  rw [h i j,tariff_exact]
  simp [q]

theorem cost_ok (hv : 1 ≤ v) (ha : Obstruction K d A) (hu : Cap.symm K) (hs : ∀ i j, K i j = K j i)
    (h : Fits U K) (hc : Limit v A c) (i : Axis) :
    quote K (masses A) i / v ≤ vector (TinyNative.Delta.cost Pole.tariff U c) i := by
  have e : quote K (masses A) i = quote K (masses A) (face i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases i with ⟨i,b,m⟩
    cases b
    · change K (i,false,m) j * _ = K (swap (i,false,m)) j * _
      rw [hs,hs (swap _),hu]
    rfl
  rw [e,TinyNative.Delta.cost,vector_create,Rat.cast_min]
  exact le_min (dual_ok hv ha hu h hc _ _ _) (dual_ok hv ha hu h hc _ _ _)

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

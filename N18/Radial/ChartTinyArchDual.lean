import N18.Radial.ChartTinyDeltaDual
import N18.Radial.ChartTinyArchEnd
import N18.Radial.ChartTinyWeightLimit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Cap (mid twin swap)
variable {d : Table → ℝ} {A : Set Table} {K : Rates} {U : Cells}
    {bs : List Block} {c : Values}

theorem tariff_exact (b : Bool) (j : KeyId) :
    (TinyNative.Delta.tariff Pole.tariff b j:ℝ) = sizeFee b j := by
  by_cases e : j.val < 9 <;> cases b <;> simp [e,TinyNative.Delta.tariff,Pole.tariff_eq,sizeFee]

theorem seed_ok (ha : Obstruction K d A) : Budget A (seed Wing.capacity) := by
  intro i
  rw [seed,vector_create,Rat.cast_mul,Native.weight_eq,Pole.weight_eq]
  exact Wing.cap_ok ha i

theorem dual_ok (ha : Obstruction K d A) (hu : Cap.symm K) (h : Fits U K)
    (hc : Budget A c) (b : Bool) (i : Axis) (p : ℚ) :
    quote K (masses A) i ≤ (TinyNative.Delta.dual Pole.tariff b c (U i) p:ℝ) := by
  let q := max 0 p
  have hs : (∑ j : Axis, sizeFee b j.1 * twin (masses A) j) ≤ sizeLimit b :=
    (Cap.sum_twin (f := fun j => sizeFee b j.1) (fun _ => rfl) (masses A)).trans_le (ha.size_cut b)
  have hn (j : Axis) : 0 ≤ twin (masses A) j := by
    rw [← Cap.mid_total]; exact integral_nonneg (Cap.mid_nn j)
  have hv := knapsack hs hn hc (p := (q:ℝ)) (by exact_mod_cast (le_max_left (0:ℚ) p)) (K i)
  rw [← Cap.twin_quote hu]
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

theorem cost_ok (ha : Obstruction K d A) (hu : Cap.symm K) (hs : ∀ i j, K i j = K j i)
    (h : Fits U K) (hc : Budget A c) (i : Axis) :
    quote K (masses A) i ≤ vector (TinyNative.Delta.cost Pole.tariff U c) i := by
  have e : quote K (masses A) i = quote K (masses A) (face i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases i with ⟨i,b,m⟩
    cases b
    · change K (i,false,m) j * _ = K (swap (i,false,m)) j * _
      rw [hs,hs (swap _),hu]
    rfl
  rw [e,TinyNative.Delta.cost,vector_create,Rat.cast_min]
  exact le_min (dual_ok ha hu h hc _ _ _) (dual_ok ha hu h hc _ _ _)

theorem Covered.sweep (g : Covered d A bs) (ha : Obstruction K d A) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (h : Fits U K) (hc : Budget A c) (n : ℕ) :
    Covered d A (TinyNative.Delta.sweep Pole.tariff U n c bs) := by
  induction n generalizing c bs with
  | zero => exact g
  | succ n ih =>
    rw [TinyNative.Delta.sweep]
    exact ih (g.trim ha (cost_ok ha hu hs h (g.update hc))) (g.update hc)

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

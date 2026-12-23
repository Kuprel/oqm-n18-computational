import N18.Radial.ChartLatitudeMeridianIteration

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch

def allocate (K : Bank.Rates) (i j : Axis) := if live i then K i j else 0

def finalPrices (U : TinyNative.Cells) (m : Axis → ℚ) :=
  let v := prices U m
  fun i => if live i then v i else 0

theorem split_pair {K : Bank.Rates} (hn : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i)
    (ho : ∀ i j, live i = false → live j = false → K i j = 0)
    (i j : Axis) : K i j ≤ allocate K i j + allocate K j i := by
  cases a : live i <;> cases b : live j <;> simp only [allocate, a, b,
    Bool.false_eq_true,if_true,if_false,zero_add,add_zero]
  · exact (ho i j a b).le
  · exact (hs i j).le
  · exact le_rfl
  · exact le_add_of_nonneg_right (hn _ _)

theorem allocated_le {K : Bank.Rates} {U : TinyNative.Cells} {m : Axis → ℚ} {A : Set Table}
    (hn : ∀ i j, 0 ≤ K i j) (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hm : ∀ i, masses A i ≤ (m i:ℝ)) (i : Axis) :
    Tiny.quote (allocate K) (masses A) i ≤ (finalPrices U m i:ℝ) := by
  cases e : live i
  · simp [Tiny.quote, allocate, finalPrices, e]
  · simpa only [Tiny.quote, allocate, finalPrices, e, if_true] using prices_ok hn hb hm i

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

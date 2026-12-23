import N18.Radial.ChartLatitudeFluxContribution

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

open Pole Arch.Fleet TinyNative.Delta.Quick TinyNative.Delta.Shifted.Credit
namespace Linear

theorem post_ok (s : Stream.Slice) (f : Stream.Face) (v : Axis → ℚ)
    (a : Meter.Grid) (i : ℕ) :
    Credit.cost a v + amount f s i v ≤
      Credit.cost (post Native.table s f a (arc s.n i)) v := by
  have he : motion s f (location s f (arc s.n i)) = f.speed s i := rfl
  rw [post,amount]
  rw [he]
  split
  next h => rw [h,zero_div,zero_mul,add_zero]
  exact cost_add _ _ _ _

theorem add_list {β γ : Type} (g : γ → ℚ) (h : β → ℚ) (f : γ → β → γ)
    (ok : ∀ a i, g a + h i ≤ g (f a i))
    (a : γ) (ls : List β) :
    g a + (ls.map h).sum ≤ g (ls.foldl f a) := by
  induction ls generalizing a with
  | nil => simp
  | cons i t ih =>
    rw [List.map_cons,List.sum_cons,List.foldl_cons,← add_assoc]
    exact (add_le_add (ok a i) le_rfl).trans (ih _)

theorem one_face (s : Stream.Slice) (v : Axis → ℚ) (a : Meter.Grid) (f : Stream.Face) :
    Credit.cost a v + ((List.range (2^s.n)).map fun i => amount f s i v).sum ≤
      Credit.cost ((arcRow s.n).foldl (post Native.table s f) a) v := by
  rw [arcRow,List.foldl_map]
  exact add_list (fun p => Credit.cost p v) _ _ (post_ok s f v) _ _

theorem computed (s : Stream.Slice) (v : Axis → ℚ) :
    value s v ≤ Credit.cost (compute Native.table s) v := by
  have hz : Credit.cost ⟨Quick.empty, Quick.empty⟩ v = 0 := by
    rw [Credit.cost,Native.sum_eq]
    apply sum_eq_zero
    intro i _
    have he : (TinyNative.Index.mk Quick.empty Quick.empty).get i = 0 := by
      simp only [TinyNative.Index.get,ite_self]
      exact empty_cell i
    simp [he,rat]
  rw [value,compute]
  simpa only [hz,zero_add] using add_list (fun p => Credit.cost p v)
    (fun f => ((List.range (2^s.n)).map fun i => amount f s i v).sum)
    (fun a f => (arcRow s.n).foldl (post Native.table s f) a) (one_face s v)
    ⟨Quick.empty, Quick.empty⟩ Stream.faces

end Linear

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

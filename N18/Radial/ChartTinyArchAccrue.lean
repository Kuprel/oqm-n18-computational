import N18.Radial.ChartTinyArchRapid
import N18.Radial.ChartTinyDeltaStock

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

theorem paid_cell (xs : Prices) (v : Row ℤ) (c : KeyId × ℤ) (i : Axis) :
    TinyNative.Delta.entry (Quick.pay xs v c) i =
      TinyNative.Delta.entry xs i + (if i.1 = c.1 then c.2 else 0) * v.get i.2.2 := by
  rw [TinyNative.Delta.entry,Quick.pay]
  change ((xs.set c.1.val (Vector.ofFn fun j => (xs.get c.1).get j + c.2 * v.get j)
    c.1.isLt)[i.1.val]).get i.2.2 = _
  rw [Vector.getElem_set]
  by_cases h : i.1 = c.1
  · simp [h,TinyNative.Delta.entry,Native.get_ofFn]
  have hm : i.1.val ≠ c.1.val := mt Fin.ext h
  simp [h,Ne.symm hm,TinyNative.Delta.entry]; rfl

theorem empty_cell (i : Axis) : TinyNative.Delta.entry Quick.empty i = 0 := by
  simp [Quick.empty,TinyNative.Delta.entry,Vector.get]

def tally (i : KeyId) (xs : List (KeyId × ℤ)) :=
  (xs.map fun x => if i = x.1 then x.2 else 0).sum

theorem accrued (xs : Prices) (v : Row ℤ) (cs : List (KeyId × ℤ)) (i : Axis) :
    TinyNative.Delta.entry (cs.foldl (fun x y => Quick.pay x v y) xs) i =
      TinyNative.Delta.entry xs i + tally i.1 cs * v.get i.2.2 := by
  induction cs generalizing xs with
  | nil => simp [tally]
  | cons c cs ih =>
    rw [List.foldl_cons,ih,paid_cell]
    simp only [tally,List.map_cons,List.sum_cons,add_mul,add_assoc]

theorem tally_ge (i : KeyId) {xs : List (KeyId × ℤ)} (h : ∀ x ∈ xs, 0 ≤ x.2) :
    0 ≤ Quick.find xs i ∧ Quick.find xs i ≤ tally i xs := by
  induction xs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons c cs ih =>
    have hh := h c (List.mem_cons_self ..)
    obtain ⟨a,b⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    rcases c with ⟨k,w⟩
    rw [Quick.find]
    simp only [tally,List.map_cons,List.sum_cons]
    split
    · exact ⟨hh,le_add_of_nonneg_right (a.trans b)⟩
    rw [zero_add]
    exact ⟨a,b⟩

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchAccrue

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

theorem up_nn {x : ℚ} (h : 0 ≤ x) : 0 ≤ Quick.up x :=
  rat_strict.le_iff_le.mp (rat_zero.trans_le (h.trans (le_up x)))

theorem CorrectClip.nn {b : Clip} (h : CorrectClip b) :
    (∀ x ∈ b.k.caps, 0 ≤ x.2) ∧ ∀ j, 0 ≤ b.k.mass.get j := by
  rw [h.basis]
  constructor
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact up_nn (h.heights k hk)
  intro j
  rw [readBasis,Native.get_ofFn]
  exact up_nn (h.mass j)

theorem accumulate_ge (xs : Prices) {b : Clip} (h : CorrectClip b)
    (hb : 0 ≤ b.f) (i : Axis) :
    TinyNative.Delta.entry xs i + b.capacity i ≤ TinyNative.Delta.entry (Quick.accumulate xs b) i := by
  rw [Quick.accumulate,accrued,Native.get_ofFn]
  have hm := (tally_ge i.1 h.nn.1).2
  have e := mul_le_mul_of_nonneg_right hm (mul_nonneg (h.nn.2 i.2.2) hb)
  apply add_le_add le_rfl
  rw [Clip.capacity]
  split
  · next eq => rw [eq,zero_mul] at e; exact e
  rw [mul_assoc]
  exact e

theorem accrued_all (xs : Prices) {bs : List Clip} (h : Sound bs)
    (hb : ∀ b ∈ bs, 0 ≤ b.f) (i : Axis) :
    TinyNative.Delta.entry xs i + (bs.map fun b => b.capacity i).sum ≤ TinyNative.Delta.entry (bs.foldl Quick.accumulate xs) i := by
  induction bs generalizing xs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons,List.sum_cons,List.foldl_cons,← add_assoc]
    exact (add_le_add_left (accumulate_ge xs (h b (List.mem_cons_self ..))
      (hb b (List.mem_cons_self ..)) i) _).trans
      (ih _ (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
        (fun _ hm => hb _ (List.mem_cons_of_mem _ hm)))

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

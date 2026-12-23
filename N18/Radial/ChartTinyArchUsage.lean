import N18.Radial.ChartTinyArchClip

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

theorem capacity_eq (b : Clip) (i : Axis) :
    price3 (b.capacity i) =
      rat (Quick.find b.k.caps i.1) * rat (b.k.mass.get i.2.2) * rat b.f := by
  rw [Clip.capacity]
  split
  · next e => simp [e,price3,rat]
  exact price3_mul _ _ _

theorem CorrectClip.capacity {b : Clip} (h : CorrectClip b)
    (hz : 0 ≤ b.decode.frac) (i : Axis) :
    b.decode.mass i ≤ price3 (b.capacity i) := by
  rw [capacity_eq,h.basis,Block.mass]
  let e := b.raw.e
  have a : Envelope.height e.caps i.1 ≤ rat (Quick.find (readBasis e).caps i.1) :=
    find_le _ _
  have v : e.mass.get i.2.2 ≤ rat ((readBasis e).mass.get i.2.2) := by
    rw [readBasis,Native.get_ofFn]
    exact le_up _
  have hh := (height_nn h.heights i.1).trans a
  have hm := (h.mass i.2.2).trans v
  split
  · exact mul_nonneg (mul_nonneg hh hm) hz
  exact mul_le_mul_of_nonneg_right (mul_le_mul a v (h.mass _) hh) hz

theorem price3_sum (xs : List ℤ) : price3 xs.sum = (xs.map price3).sum := by
  induction xs with
  | nil => simp [price3]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,← ih]
    simp [price3,add_div]

def Sound (bs : List Clip) := ∀ b ∈ bs, CorrectClip b

theorem decode_nn {bs : List Block} {D : Set Table} {d : Table → ℝ}
    (h : Cover d D bs) {b : Block} (hb : b ∈ bs) : 0 ≤ b.frac := by
  induction h with
  | nil _ => contradiction
  | cons u _ _ ih =>
    rcases List.mem_cons.mp hb with rfl|k
    · exact u.frac.1.le
    exact ih k

theorem total_le {bs : List Clip} {D : Set Table} {d : Table → ℝ}
    (h : Cover d D (bs.map Clip.decode)) (g : Sound bs) (i : Axis) :
    vector (TinyNative.Delta.totals (bs.map Clip.decode)) i ≤ vector (usage bs) i := by
  rw [TinyNative.Delta.totals,usage,vector_create,vector_create]
  refine Rat.cast_le.mpr ?_
  change _ ≤ price3 _
  rw [price3_sum,List.map_map,List.map_map]
  exact sum_list fun b hb =>
    (g b hb).capacity (decode_nn h (List.mem_map.mpr ⟨b,hb,rfl⟩)) (face i)

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

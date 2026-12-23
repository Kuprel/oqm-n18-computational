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

theorem total_le {q : ℚ} {bs : List Clip} {D : Set Table} {d : Table → ℝ}
    (h : Cover d D (lengthen q (bs.map Clip.decode))) (g : Sound bs) (i : Axis) :
    vector (TinyNative.Delta.totals (bs.map Clip.decode)) i ≤ vector (usage bs) i := by
  rw [TinyNative.Delta.totals,usage,vector_create,vector_create]
  refine Rat.cast_le.mpr ?_
  change _ ≤ price3 _
  rw [price3_sum,List.map_map,List.map_map]
  exact sum_list fun b hb =>
    (g b hb).capacity (decode_nn h (b := raiseBy q b.decode) (List.mem_map.mpr ⟨b.decode,List.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩)) (face i)

variable {q : ℚ} {d : Table → ℝ} {A : Set Table} {bs : List Clip} {K : Bank.Rates} {U : Cells} {c p : Values}
theorem improve_ok (hq : 0 < q) (h : Seen q d A (bs.map Clip.decode)) (g : Sound bs) (hc : Limit q A c) :
    Limit q A (improve c bs) := by
  have h₁ := Seen.totals hq h
  obtain ⟨D,h,_⟩ := h
  intro i
  rw [improve,vector_create,entry_face,entry_face,Rat.cast_min]
  exact le_min (hc i) ((h₁ i).trans (total_le h g i))


theorem sparse_ok (hq : 0 < q) (h : Seen q d A (bs.map Clip.decode)) (g : Sound bs) (hc : Limit q A c) :
    Limit q A (fastStock c bs) := by
  have h₁ := improve_ok hq h g hc
  obtain ⟨D,h,_⟩ := h
  have hb (b : Clip) (hm : b ∈ bs) : 0 ≤ b.f :=
    rat_strict.le_iff_le.mp (rat_zero.trans_le (decode_nn h (b := raiseBy q b.decode) (List.mem_map.mpr ⟨b.decode,List.mem_map.mpr ⟨b,hm,rfl⟩,rfl⟩)))
  intro i
  refine (h₁ i).trans ?_
  have hc := accrued_all Quick.empty g hb (face (face i))
  rw [empty_cell,zero_add] at hc
  rw [improve,fastStock,vector_create,vector_create]
  refine Rat.cast_le.mpr (min_le_min le_rfl ?_)
  rw [usage,entry_create]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr hc) cube_q.le

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchStock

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

variable {d : Table → ℝ} {A : Set Table} {bs : List Clip}
    {K : Bank.Rates} {U : Cells} {c : Values}

theorem sparse_ok (h : Covered d A (bs.map Clip.decode)) (g : Sound bs) (hc : Budget A c) :
    Budget A (fastStock c bs) := by
  have h₁ := improve_ok h g hc
  obtain ⟨D,h,_⟩ := h
  have hb (b : Clip) (hm : b ∈ bs) : 0 ≤ b.f :=
    rat_strict.le_iff_le.mp (rat_zero.trans_le (decode_nn h (List.mem_map.mpr ⟨b,hm,rfl⟩)))
  intro i
  refine (h₁ i).trans ?_
  have hc := accrued_all Quick.empty g hb (face (face i))
  rw [empty_cell,zero_add] at hc
  rw [improve,fastStock,vector_create,vector_create]
  refine Rat.cast_le.mpr (min_le_min le_rfl ?_)
  rw [usage,entry_create]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr hc) cube_q.le

theorem sparse (h : Covered d A (bs.map Clip.decode)) (g : Sound bs)
    (ha : Obstruction K d A) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (hf : Fits U K) (hc : Budget A c) (n : ℕ) :
    Covered d A ((runPeel Pole.tariff U n c bs).map Clip.decode) := by
  induction n generalizing c bs with
  | zero => exact h
  | succ n ih =>
    rw [runPeel]
    have m := sparse_ok h g hc
    exact ih (narrow h g ha (cost_ok ha hu hs hf m)) (g.prune _) m

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchPrune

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
    {K : Bank.Rates} {U : Cells} {c p : Values}

theorem improve_ok (h : Covered d A (bs.map Clip.decode)) (g : Sound bs) (hc : Budget A c) :
    Budget A (improve c bs) := by
  have h₁ := h.totals
  obtain ⟨D,h,_⟩ := h
  intro i
  rw [improve,vector_create,entry_face,entry_face,Rat.cast_min]
  exact le_min (hc i) ((h₁ i).trans (total_le h g i))

theorem narrow (h : Covered d A (bs.map Clip.decode)) (g : Sound bs)
    (ha : Obstruction K d A) (v : ∀ i, quote K (masses A) i ≤ vector p i) :
    Covered d A ((Quick.prune (Quick.ask p) bs).map Clip.decode) := by
  obtain ⟨D,h,z⟩ := h
  refine ⟨_,pruned h g _,?_⟩
  filter_upwards [ae_restrict_mem ha.meas,z] with x hx hy
  exact ⟨hy,(ha.active x hx).trans (bill_mono (fun i => (v i).trans (asking p i)) x)⟩

theorem peeled (h : Covered d A (bs.map Clip.decode)) (g : Sound bs)
    (ha : Obstruction K d A) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (hf : Fits U K) (hc : Budget A c) (n : ℕ) :
    Covered d A ((Quick.peel Pole.tariff U n c bs).map Clip.decode) := by
  induction n generalizing c bs with
  | zero => exact h
  | succ n ih =>
    rw [Quick.peel]
    have m := improve_ok h g hc
    exact ih (narrow h g ha (cost_ok ha hu hs hf m)) (g.prune _) m

theorem packed {xs : List Block} (h : (xs.map Quick.pack).all Clip.ok = true) :
    checkBlocks xs = true ∧ Sound (xs.map Quick.pack) ∧
      (xs.map Quick.pack).map Clip.decode = xs := by
  have hz (b : Block) (hb : b ∈ xs) :=
    init_ok (b := b) (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  refine ⟨List.all_eq_true.mpr (fun b hb => decide_eq_true (hz b hb).2.1),?_,?_⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact (hz b hb).1
  rw [List.map_map]
  have he : xs.map (Clip.decode ∘ Quick.pack) = xs.map id :=
    List.map_congr_left fun b hb => (hz b hb).2.2
  exact he.trans (List.map_id _)

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

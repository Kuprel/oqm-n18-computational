import N18.Radial.ChartTinyArchLeeGuard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Downwind
open TinyNative.Delta.Quick Fleet

theorem sound_peel {bs : List Clip} (h : Sound bs) (U : Cells)
    (c : Values) (n : ℕ) : Sound (runPeel Pole.tariff U n c bs) := by
  induction n generalizing bs c with
  | zero => exact h
  | succ n ih =>
    rw [runPeel]
    exact ih (h.prune _) _

theorem final_price {d : Table → ℝ} {A : Set Table} {bs : List Clip}
    {K : Bank.Rates} {U : Cells}
    (h : Covered d A (bs.map Clip.decode)) (g : Sound bs)
    (ha : Obstruction K d A) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (hf : Fits U K)
    (x : Table) (hx : x ∈ A) :
    d x ≤ bill mark (vector
      (TinyNative.Delta.cost Pole.tariff U (fastStock (seed Wing.capacity) bs))) x :=
  (ha.active x hx).trans
    (bill_mono (cost_ok ha hu hs hf (Fleet.sparse_ok h g (seed_ok ha))) x)

theorem restrict_cover {d : Table → ℝ} {A B : Set Table} {bs : List Block}
    (h : Covered d A bs) (hb : B ⊆ A) : Covered d B bs := by
  obtain ⟨D,h,e⟩ := h
  exact ⟨D,h,ae_mono (Measure.restrict_mono hb le_rfl) e⟩

end Downwind
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

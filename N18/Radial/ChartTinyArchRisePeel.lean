import N18.Radial.ChartTinyArchRiseDual
import N18.Radial.ChartTinyArchRisePrune
import N18.Radial.ChartTinyArchRiseStock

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

variable {q : ℚ} {d : Table → ℝ} {A : Set Table} {bs : List Clip} {K : Bank.Rates} {U : Cells} {c p : Values}

theorem active (hq : 0 < q) (ha : Obstruction K d A) {x : Table} (hx : x ∈ A)
    (v : ∀ i, quote K (masses A) i / q ≤ vector p i) :
    fees q d x ≤ bill mark (vector p) x := by
  have h := div_le_div_of_nonneg_right (ha.active x hx) (Rat.cast_nonneg.mpr hq.le)
  unfold bill at h
  rw [Finset.sum_div] at h
  simp only [mul_div_assoc] at h
  exact h.trans (bill_mono v x)

theorem narrow (hq : 0 < q) (h : Seen q d A (bs.map Clip.decode)) (g : Sound bs)
    (ha : Obstruction K d A) (v : ∀ i, quote K (masses A) i / q ≤ vector p i) :
    Seen q d A ((Quick.prune (Quick.ask p) bs).map Clip.decode) := by
  obtain ⟨D,h,z⟩ := h
  refine ⟨_,pruned h g _,?_⟩
  filter_upwards [ae_restrict_mem ha.meas,z] with x hx hy
  exact ⟨hy,active hq ha hx (fun i => (v i).trans (asking p i))⟩

theorem sparse (hq : 1 ≤ q) (h : Seen q d A (bs.map Clip.decode)) (g : Sound bs)
    (ha : Obstruction K d A) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (hf : Fits U K) (hc : Limit q A c) (n : ℕ) :
    Seen q d A ((runPeel Pole.tariff U n c bs).map Clip.decode) := by
  induction n generalizing c bs with
  | zero => exact h
  | succ n ih =>
    rw [runPeel]
    have hp := zero_lt_one.trans_le hq
    have m := sparse_ok hp h g hc
    exact ih (narrow hp h g ha (cost_ok hq ha hu hs hf m)) (g.prune _) m

theorem final_price (hq : 1 ≤ q)
    (h : Seen q d A (bs.map Clip.decode)) (g : Sound bs)
    (ha : Obstruction K d A) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (hf : Fits U K)
    (x : Table) (hx : x ∈ A) :
    fees q d x ≤ bill mark (vector
      (TinyNative.Delta.cost Pole.tariff U (fastStock (seed Wing.capacity) bs))) x :=
  active (zero_lt_one.trans_le hq) ha hx
    (cost_ok hq ha hu hs hf (sparse_ok (zero_lt_one.trans_le hq) h g (seed_ok hq ha)))

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

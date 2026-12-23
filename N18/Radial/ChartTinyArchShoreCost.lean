import N18.Radial.ChartTinyArchShorePrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace ShoreBound
open Threshold
variable {v : ℚ} {ps : List Patch} {r : ℝ} {K : Bank.Rates} {A : Set Table}

theorem support_price
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, rule v (Bank.both r ps) i j ≤ K i j)
    (ha : ∀ᵐ x ∂tableLaw.restrict A, Skewed.sheltered v x) :
    quadratic (Bank.both r ps) (masses A) ≤ quadratic K (masses A) := by
  have hk (i j) := (rule_nn (v := v) hn i j).trans (hu i j)
  have e : ∀ i j, Bank.both r ps i j = Bank.both r ps j i := fun _ _ => add_comm _ _
  have h := link_kernel mark_nn mark_meas mark_int hn e
  have k := link_kernel mark_nn mark_meas mark_int hk hs
  unfold masses
  rw [← link_cross mark_int h A,← link_cross mark_int k A,row_cross h,row_cross k]
  refine integral_mono_ae (row_int h A).integrableOn (row_int k A).integrableOn ?_
  filter_upwards [ha] with x hx
  refine integral_mono_ae (h.rows x).integrableOn (k.rows x).integrableOn ?_
  filter_upwards [ha] with y hy
  exact (bounded r ps hx hy).trans (Downwind.link_mono hu x y)

open Arch.Directed

theorem crop {ps : List Patch} {r : ℝ} {Q : Scenario} {p : Arch.Directed.Pair} {A : Set Table}
    {K : Bank.Rates} (hm : Measurable Q.f)
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, rule v (Bank.both r ps) i j ≤ K i j)
    (h : Obstruction (Bank.both r ps) (net Q p) A)
    (ha : ∀ᵐ x ∂tableLaw.restrict A, Skewed.sheltered v x) :
    ∃ B ⊆ A, Obstruction K (net Q p) B := by
  have hk (i j) := (rule_nn (v := v) hn i j).trans (hu i j)
  obtain ⟨B,hb,hb',bad,act⟩ := trim_bad mark_nn mark_meas mark_int hk hs
    (net_meas hm p) (net_int Q p) h.meas
    (h.bad.trans_le (support_price hn hs hu ha))
  have sub := Set.preimage_mono (f := northTag) hb
  refine ⟨B,hb,hb',?_,(measureReal_mono sub).trans h.mass,bad,act⟩
  exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
    (ae_of_all _ NorthSize.weight_nn) (ae_of_all _ fun _ h => sub h)).trans h.size

end ShoreBound

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

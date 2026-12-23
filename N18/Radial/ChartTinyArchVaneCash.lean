import N18.Radial.ChartTinyArchVaneRoute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

theorem after {ps : List Patch} {r : ℝ} {Q : Scenario} {p : Pair} {A : Set Table}
    {K : Bank.Rates} (hm : Measurable Q.f)
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, Orbit.averaged (Bank.both r ps) i j ≤ K i j)
    (h : Obstruction (Bank.both r ps) (net Q p) A) :
    ∃ B ⊆ A, Obstruction K (net Q p) B := by
  have hk (i j) := (Orbit.averaged_nn hn i j).trans (hu i j)
  obtain ⟨B,hb,hb',bad,act⟩ := trim_bad mark_nn mark_meas mark_int hk hs
    (net_meas hm p) (net_int Q p) h.meas
    (h.bad.trans_le (Orbit.quadratic_le hn hs hu A))
  have sub := Set.preimage_mono (f := northTag) hb
  refine ⟨B,hb,hb',?_,(measureReal_mono sub).trans h.mass,bad,act⟩
  exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
    (ae_of_all _ NorthSize.weight_nn) (ae_of_all _ fun _ h => sub h)).trans h.size

end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

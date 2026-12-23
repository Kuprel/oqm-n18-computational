import N18.Radial.ChartLatitudeFluxLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

namespace Ledger

def Limited (K : Bank.Rates) (l r : ℝ) (w : Axis → ℝ) :=
  ∃ v, Fare K l r v ∧ ∀ i, ¬partner i → v i ≤ w i

namespace Limited
variable {K : Bank.Rates} {a b l r m : ℝ} {v w z : Axis → ℝ}

theorem narrow (h : Limited K l r v) (ha : l ≤ a) (hb : b ≤ r) :
    Limited K a b v := by
  obtain ⟨u,h,hv⟩ := h
  exact ⟨u,h.narrow ha hb,hv⟩

theorem widen (h : Limited K l r v) (hv : ∀ i, ¬partner i → v i ≤ w i) :
    Limited K l r w := by
  obtain ⟨u,h,hu⟩ := h
  exact ⟨u,h,fun i hi => (hu i hi).trans (hv i hi)⟩

theorem pair (h : Limited K l m v) (g : Limited K m r w)
    (hv : ∀ i, ¬partner i → v i ≤ z i)
    (hw : ∀ i, ¬partner i → w i ≤ z i) :
    Limited K l r z := by
  obtain ⟨u,h,hu⟩ := h
  obtain ⟨t,g,ht⟩ := g
  refine ⟨fun i => max (u i) (t i), h.combine g (fun _ => le_max_left ..)
    (fun _ => le_max_right ..),?_⟩
  exact fun i hi => max_le ((hu i hi).trans (hv i hi)) ((ht i hi).trans (hw i hi))

theorem measured {q : Meter.Span} {U : TinyNative.Index (TinyNative.Index ℚ)}
    (hk : ∀ i j, K i j ≤ (U.read i j:ℝ)) (h : Valid q) :
    Limited K q.left q.right (fun i => ((toll Pole.Native.table q U).get i:ℝ)) := by
  refine ⟨_,fare hk h,?_⟩
  intro i hi
  change ¬9 ≤ i.1.val at hi
  simp only [toll_eq,if_neg hi,le_refl]

end Limited
end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

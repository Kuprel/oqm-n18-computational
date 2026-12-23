import N18.Radial.ChartLatitudeFluxLimited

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

theorem account {K : Bank.Rates} {T : Tilt} {n : ℕ}
    {v : ℕ → Axis → ℝ} {w : Axis → ℝ} (h : T.t < 1)
    (hh : ∀ i j, partner i → partner j → K i j = 0)
    (hz : ∀ i, partner i → w i = 0)
    (hv : ∀ j < n+1, Limited K (parcel T n j) (parcel T n (j+1)) (v j))
    (hp : ∀ i, ¬partner i →
      (reach T/(n+1:ℕ)) * ∑ j ∈ Finset.range (n+1), v j i ≤ w i) :
    FreeBound T K w := by
  have ha (j : ℕ) : ∃ u : Axis → ℝ, j < n+1 →
      Fare K (parcel T n j) (parcel T n (j+1)) u ∧ ∀ i, ¬partner i → u i ≤ v j i := by
    by_cases e : j < n+1
    · obtain ⟨u,g,p⟩ := hv j e
      exact ⟨u,fun _ => ⟨g,p⟩⟩
    exact ⟨v j,fun x => (e x).elim⟩
  choose u hu using ha
  have h' : FreeBound T K (fun i =>
      (reach T/(n+1:ℕ)) * ∑ j ∈ Finset.range (n+1), u j i) :=
    FreeBound.of_parcels (n:=n) (v:=u) h (fun j hj => (hu j hj).1) (fun _ => le_rfl)
  refine h'.trim hh ?_ hz
  intro i hi
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (reach_nn _) (by positivity)))
    (hp i hi)
  exact Finset.sum_le_sum (fun j hj => (hu j (Finset.mem_range.mp hj)).2 i hi)

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

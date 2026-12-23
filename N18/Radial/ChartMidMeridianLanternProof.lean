import N18.Radial.ChartMidMeridianLanternPack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.LanternPack
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers Tiny.Focus Tiny.Focus.LatitudeBand.Grid


open RoutePack TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Chart.Tiny.Focus.Ledger
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


variable {rows : List FareRow} {x y a b n : ℕ} {ts : List Stamp}

theorem ready (hv : ∀ q ∈ rows, FareRow.valid q)
    (h : valid rows y a b n x ts = true) :
    Joint.Sharing.Ready (patch x y a b) (ts.map Stamp.tariff) := by
  induction ts generalizing x with
  | nil => simp [valid] at h
  | cons s rest ih =>
    rw [valid,Bool.and_eq_true] at h
    have p := part hv h.1
    rcases h with ⟨_,h⟩
    split at h
    · next he =>
      have hr := List.isEmpty_iff.mp he
      rw [hr,List.map_cons,List.map_nil,← of_decide_eq_true h]
      exact p
    have q := ih h
    rw [List.map_cons]
    constructor
    · intro T hT ht r hr hb
      rcases le_total T.t ((s.stop/1000000:ℚ):ℝ) with u|u
      · have z : (patch x s.stop a b).contains T := ⟨⟨hT.1.1,u⟩,hT.2⟩
        obtain ⟨w,hw,hf⟩ := p.1 T z ht r hr hb
        exact ⟨w,List.mem_cons.mpr (.inl (List.mem_singleton.mp hw)),hf⟩
      have z : (patch s.stop y a b).contains T := ⟨⟨u,hT.1.2⟩,hT.2⟩
      obtain ⟨w,hw,hf⟩ := q.1 T z ht r hr hb
      exact ⟨w,List.mem_cons_of_mem _ hw,hf⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|u
    · exact p.2 _ (List.mem_singleton_self _)
    exact q.2 _ u

theorem ok (hv : ∀ q ∈ rows, FareRow.valid q) (n : ℕ) (ts : List Stamp) (s k m : ℕ)
    (hy : y < 990000) (hc : run rows x y a b n ts s k m = true) : Area.Done x y a b := by
  rw [run,Bool.and_eq_true] at hc
  exact Joint.Sharing.region (P := patch x y a b) rfl hy hc.2 (ready hv hc.1)

end Chart.First.Inland.LanternPack
end
end N18.Interpolation.LabelLaw.Ball

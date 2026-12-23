import N18.Radial.ChartMidMeridianCapeGrid
import N18.Radial.ChartLatitudeMeridianWhole

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.CapeGrid
open Tiny.Focus Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack RoutePack


open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Joint Joint.Forest
set_option maxHeartbeats 1400000

variable {x y a b n s : ℕ} {ns : List ℕ} {ts : List Stamp} {rows : List FareRow}

theorem wholePiece (hv : ∀ q ∈ rows, FareRow.valid q)
    (h : trial rows (matrix a b).read (board (matrix a b).read) x y a b n ts s ns = true) :
    Latitude.Dawn.Done x y a b := by
  simp only [trial,Bool.and_eq_true,proofAt_eq] at h
  exact StrandPack.wholeRegion (P := patch x y a b) rfl (of_decide_eq_true h.1.1)
    h.2 (LanternPack.ready hv h.1.2)

theorem wholeOk (hv : ∀ q ∈ rows, FareRow.valid q) (n s : ℕ) (ns : List ℕ) (us : List Section)
    (h : run rows x y a b n s ns us = true) : Latitude.Dawn.Done x y a b := by
  unfold run at h
  induction us generalizing x with
  | nil => simp [along] at h
  | cons u us ih =>
    rw [along,Bool.and_eq_true] at h
    obtain ⟨hc,h⟩ := h
    have p : Latitude.Dawn.Done x u.stop a b := wholePiece hv hc
    split at h
    · rw [← of_decide_eq_true h]
      exact @p
    intro p₀ t E hp hq ht hr hu he
    exact Latitude.Dawn.above (b := u.stop) p (ih h) hp hq ht hr hu he


end Chart.First.Inland.CapeGrid
end
end N18.Interpolation.LabelLaw.Ball

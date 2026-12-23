import N18.Radial.ChartLatitudeMeridianJointCached

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint
open Pole Chart.Tiny.Focus.Ledger

theorem proved {P : PatchBox} {ss : List Fence} {W : Walk}
    {w : Axis → ℚ} {n j : ℕ} {A : ℕ → FareRow}
    (hc : certify P ss W w n = true)
    (hf : checks P j A w = true) (hv : ∀ k < j+1, (A k).valid)
    {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : t < 99/100)
    (hb : bias p ∈ Icc (P.small:ℝ) P.large)
    (hy : t ∈ Icc (P.lo:ℝ) P.hi)
    {E : Set Frame} (hE : Shape E) : Offers.paid hp hq ht E := by
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((P.small/(3/50):ℚ):ℝ) ((P.large/(3/50):ℚ):ℝ) := by
    unfold bias at hb
    rw [interpolation]; push_cast
    constructor <;> linarith only [hb.1,hb.2]
  have hbox : P.contains Q.T := ⟨hy,hb⟩
  have ht' : Q.T.t < 1 := show t < 1 from by linarith
  obtain ⟨free,hz⟩ := checked_rates hbox ht' hf hv (parameter_bounds hp hq) hr
  have hi : (frameOf P).pole = true ↔ 99/100 ≤ t := by simp [frameOf,hl.not_ge]
  rw [certify,Bool.and_eq_true,cached_eq] at hc
  exact paid hp hq ht ((frameOf P).setup hb hy) (First.Inland.Arch.prepared _ hp hq ht hi)
    hc.1 (by change Q.T.k ≤ ((1:ℚ):ℝ); rw [Rat.cast_one]; exact Q.T.k_le)
    (limit_inside Q.T) hz free (Arch.Directed.bound_ok highPairs hr) hc.2 hE

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

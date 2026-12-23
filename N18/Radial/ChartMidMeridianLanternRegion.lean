import N18.Radial.ChartMidMeridianLanternCache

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
namespace Grid.Joint.Sharing
open Pole Chart.Tiny.Focus.Ledger


def Ready (P : PatchBox) (ws : List Lantern.Tariff) :=
  (∀ T, P.contains T → T.t < 1 → ∀ r ∈ Icc (0:ℝ) 1,
    r ∈ Icc ((P.small/(3/50):ℚ):ℝ) ((P.large/(3/50):ℚ):ℝ) →
      ∃ w ∈ ws, FreeBound T (Bank.both r highPairs) (fun i => (w i:ℝ))) ∧
    (∀ w ∈ ws, ∀ i, Tiny.partner i → w i = 0)

theorem proved {P : PatchBox} {ss : List Fence} {W : Walk}
    {ws : List Lantern.Tariff} {n k' : ℕ}
    (hc : fly P ss W ws n k' = true)
    (hf : Ready P ws)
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
  obtain ⟨w,listed,free⟩ := hf.1 Q.T hbox ht' _ (parameter_bounds hp hq) hr
  have hi : (frameOf P).pole = true ↔ 99/100 ≤ t := by simp [frameOf,hl.not_ge]
  rw [fly,Bool.and_eq_true,sweep_eq] at hc
  exact paid hp hq ht ((frameOf P).setup hb hy) (First.Inland.Arch.prepared _ hp hq ht hi)
    hc.1 (by change Q.T.k ≤ ((1:ℚ):ℝ); rw [Rat.cast_one]; exact Q.T.k_le)
    (limit_inside Q.T) (hf.2 w listed) free (Arch.Directed.bound_ok highPairs hr) listed hf.2 hc.2 hE

theorem region {P : PatchBox} {ss : List Fence} {W : Walk}
    {ws : List Lantern.Tariff} {n k' : ℕ}
    {a b i k : ℕ} (hP : P = ⟨a/1000000,b/1000000,i/1000000,k/1000000⟩)
    (hl : b < 990000)
    (hc : fly P ss W ws n k' = true)
    (hf : Ready P ws) :
    First.Inland.Area.Done a b i k := by
  intro p t E hp h ht z x he
  have hi : t < 99/100 := by
    have e : (b:ℝ) < 990000 := by exact_mod_cast hl
    have g := z.1.2
    unfold Mesh.rad at g
    linarith
  refine proved hc hf hp h.2 ht hi ?_ ?_ he
  · rw [hP]
    simpa only [Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using x
  rw [hP]
  simpa only [Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using z.1

end Grid.Joint.Sharing

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

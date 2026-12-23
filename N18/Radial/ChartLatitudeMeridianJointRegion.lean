import N18.Radial.ChartLatitudeMeridianJointProved
import N18.Radial.ChartFirstInlandArea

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
open Chart.Tiny.Focus.Ledger

theorem region {P : PatchBox} {ss : List Fence} {W : Walk}
    {w : Axis → ℚ} {n j : ℕ} {A : ℕ → FareRow}
    {a b i k : ℕ} (hP : P = ⟨a/1000000,b/1000000,i/1000000,k/1000000⟩)
    (hl : b < 990000)
    (hc : certify P ss W w n = true)
    (hf : checks P j A w = true) (hv : ∀ t < j+1, (A t).valid) :
    First.Inland.Area.Done a b i k := by
  intro p t E hp h ht z x he
  have hi : t < 99/100 := by
    have e : (b:ℝ) < 990000 := by exact_mod_cast hl
    have g := z.1.2
    unfold Mesh.rad at g
    linarith
  refine proved hc hf hv hp h.2 ht hi ?_ ?_ he
  · rw [hP]
    simpa only [Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using x
  rw [hP]
  simpa only [Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using z.1

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

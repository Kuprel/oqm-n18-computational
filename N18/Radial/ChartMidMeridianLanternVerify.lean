import N18.Radial.ChartMidMeridianLanternNarrow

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
open Pole Minted


theorem verify {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    {ws : List Lantern.Tariff} (listed : w ∈ ws)
    (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0) (n k' : ℕ) :
    Valid Q g r d w K A (Lantern.plain (Mint.board Pole.tariff U) (rat g.c.a) (rat g.c.b) w
      (PlainMint.loop (Mint.board Pole.tariff U) Wing.capacity (stored g r d)
        (Lantern.global ws) n) k') := by
  induction k' with
  | zero =>
    rw [Lantern.plain]
    have hg : ∀ i, Tiny.partner i → Lantern.global ws i = 0 := Lantern.zero off
    exact narrow (Lantern.upper listed)
      (Minted.loop_ok h k hv he hg (loosen (Lantern.upper listed) ha) ho hu hb n)
  | succ j ih =>
    rw [Lantern.plain]
    exact mint_step_ok h k hv he hw ha ho hu hb ih

def accept (U : TinyNative.Cells) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (ws : List Lantern.Tariff) (n k : ℕ) :=
  Lantern.accept Pole.tariff Wing.capacity U (stored g r d) ws n k

end Grid.Joint.Sharing

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

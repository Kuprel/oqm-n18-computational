import N18.Radial.ChartMidMeridianConiferLoop
import N18.Radial.ChartMidMeridianLanternPaid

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
namespace Grid.Joint.Forest
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

theorem advance (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    {s : Route.State} (ok : Valid Q g r d w K A s) (n : ℕ) :
    Valid Q g r d w K A (Lantern.plain (Mint.board Pole.tariff U) (rat g.c.a) (rat g.c.b) w s n) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [Lantern.plain]
    exact mint_step_ok h k hv he hw ha ho hu hb ih

def Good (Q : Scenario) (g : Base) (r : TinyNative.Delta.Rates) (d : Plan)
    (K : Bank.Rates) (A : Set Table) (ws : List Lantern.Tariff) (s : Tally.State) :=
  Tally.Valid s ∧ Valid Q g r d (global ws) K A (Tally.view s)

theorem descend {ws us : List Lantern.Tariff} {s : Tally.State}
    (h : us ⊆ ws) (ok : Good Q g r d K A ws s) : Good Q g r d K A us s :=
  ⟨ok.1,Sharing.narrow (Conifer.larger h) ok.2⟩

theorem apply_ok (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    {ws : List Lantern.Tariff} (listed : w ∈ ws)
    (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    {s : Tally.State} (ok : Good Q g r d K A ws s) (n : ℕ) :
    Good Q g r d K A ws (Conifer.apply (Mint.board Pole.tariff U) (rat g.c.a) (rat g.c.b) ws s n) := by
  obtain ⟨hs,j,e⟩ := Conifer.apply_eq (Mint.board Pole.tariff U)
    (rat g.c.a) (rat g.c.b) ws ok.1 n
  refine ⟨hs,?_⟩
  rw [e]
  exact advance h k hv he (Lantern.zero off) (Sharing.loosen (Lantern.upper listed) ha)
    ho hu hb ok.2 j

end Grid.Joint.Forest

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

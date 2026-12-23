import N18.Radial.ChartMidMeridianParkRun

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Park
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

open Shore

def start (g₁ : Base) (r : TinyNative.Delta.Rates) (ss : List Fence)
    (bs : List Tiny.Focus.Patch) (q : Tally.State) : Tally.State :=
    ⟨q.bound,Locker.start (selected g₁ r (Tally.view q).main ss),
      Recall.start (bs.map (Side.sheet g₁ r))⟩

def survivors (bank : Mint.Board) (g : Base) (r : TinyNative.Delta.Rates)
    (W : Tiny.Focus.Walk) (q : Tally.State) :=
  Side.Cove.active g r (Mint.quote bank q.bound.get).get W

theorem start_good {ws : List Lantern.Tariff} {s : Tally.State} {t : Fence → ℕ} {g₁ : Base}
    (h : Setup g Q.T) (h₁ : Setup g₁ Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (ok : Forest.Good Q g r d K A ws s)
    (hs : reaches d.u 0 (d.ss.map (revise t)) = true)
    {B : Set Table} (hm : masses B = masses A)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (off : ∀ i, Tiny.partner i → discounted ws s i = 0)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ)) :
    let q := start g₁ r (d.ss.map (revise t)) (survivors (Mint.board Pole.tariff U) g r d.leg s) s
    Tally.Valid q ∧ Valid Q g₁ r (Firth.short d d.u (d.ss.map (revise t)))
      (global [discounted ws s]) K B (Tally.view q) := by
  have ho := Sharing.narrow (cut_le ws (Tally.view s).main) ok.2
  have hp := mint_priced ha hb ok.2.1
  have hz : ∀ i, Tiny.partner i → (global [discounted ws s] i:ℝ) = 0 := by
    intro i hi
    rw [Lantern.zero (fun v hv => (List.mem_singleton.mp hv).symm ▸ off) i hi,Rat.cast_zero]
  dsimp only
  refine ⟨⟨Locker.valid_start _,Recall.valid_start _⟩,?_,?_,?_⟩
  · rw [hm]
    exact ok.2.1
  · rw [hm]
    simp only [Tally.view,start,Locker.cells_start,Firth.short]
    exact retained h h₁ ((Bool.and_eq_true _ _).mp hv).1 hs ho.2.1
  rw [hm]
  simp only [Tally.view,start,Recall.parcels_start,survivors]
  exact Side.Cove.refresh h k ((Bool.and_eq_true _ _).mp hv).2 he hz hp

end Grid.Joint.Park

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

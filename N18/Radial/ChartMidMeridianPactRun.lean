import N18.Radial.ChartMidMeridianPactStep
import N18.Radial.ChartMidMeridianParkRun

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
namespace Grid.Joint.Pledge
open Park
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

theorem advance (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hn : ∀ i j, 0 ≤ K i j)
    {zs : List Tiny.Focus.Patch}
    (hg : ∀ B ∈ zs, B.Good)
    (hs : Side.Bond.Safe Q (fun i => (w i:ℝ)) (Tiny.quote K (masses A)) zs)
    {s : Tally.State} (st : Tally.Valid s)
    (ok : Park.Valid Q g r d w K A (Tally.view s)) (n : ℕ) :
    let a := (Pact.advance U (Mint.board Pole.tariff U) (Pact.ledger U (zs.map (Side.Bond.piece g r)))
      (rat g.c.a) (rat g.c.b) w s n).1
    Tally.Valid a ∧ Park.Valid Q g r d w K A (Tally.view a) := by
  induction n with
  | zero => exact ⟨st,ok⟩
  | succ n ih =>
    rw [Pact.advance]
    dsimp only
    split
    · exact ih
    have p := Pact.tick_ok U (Mint.board Pole.tariff U) (Pact.ledger U (zs.map (Side.Bond.piece g r)))
      (rat g.c.a) (rat g.c.b) w _ ih.1
    refine ⟨p.1,?_⟩
    rw [p.2]
    exact Pledge.step h k hv hw ha ho hu hb hn hg hs ih.2

theorem check (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hn : ∀ i j, 0 ≤ K i j)
    (hk : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    (off : ∀ i, Tiny.partner i → w i = 0)
    {zs : List Tiny.Focus.Patch}
    (hg : ∀ B ∈ zs, B.Good)
    (hs : Side.Bond.Safe Q (fun i => (global [w] i:ℝ)) (Tiny.quote K (masses A)) zs)
    {s : Tally.State} (st : Tally.Valid s)
    (ok : Park.Valid Q g r d (global [w]) K A (Tally.view s)) {n : ℕ}
    (hc : Pact.run U (Mint.board Pole.tariff U) (Pact.ledger U (zs.map (Side.Bond.piece g r)))
      (rat g.c.a) (rat g.c.b) w s n = true) :
    False := by
  have hw : ∀ i, Tiny.partner i → global [w] i = 0 :=
    Lantern.zero (fun v hv => (List.mem_singleton.mp hv).symm ▸ off)
  have hq := Sharing.loosen (Lantern.upper (List.mem_singleton_self w)) ha
  have hd := (Pledge.advance h k hv hw hq ho hu hb hn hg hs st ok n).2
  have ew : (TinyNative.tabulate (global [w])).get = global [w] := funext (Native.get_eq _)
  simp only [Pact.run,ew] at hc
  exact Main.pay_stop h k ((Bool.and_eq_true _ _).mp hv).1 hw hq hu
    hn hb hk hz hd.1 hd.2.1 hc

end Grid.Joint.Pledge
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

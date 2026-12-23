import N18.Radial.ChartMidMeridianConiferValid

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



theorem run_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hn : ∀ i j, 0 ≤ K i j)
    (hk : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    {ws : List Lantern.Tariff} (listed : w ∈ ws)
    (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    {s : Tally.State} (ok : Good Q g r d K A ws s) {ns : List ℕ}
    (hc : Conifer.run (Mint.board Pole.tariff U) U (rat g.c.a) (rat g.c.b) ns s ws = true) :
    False := by
  induction ns generalizing ws s with
  | nil =>
    rw [Conifer.run,Conifer.finish_eq,Route.finish] at hc
    have hg : ∀ i, Tiny.partner i → global ws i = 0 := Lantern.zero off
    exact Main.pay_stop h k ((Bool.and_eq_true _ _).mp hv).1 hg
      (Sharing.loosen (Lantern.upper listed) ha) hu hn hb hk hz ok.2.1 ok.2.2.1 hc
  | cons n ns ih =>
    have x := apply_ok h k hv he ha ho hu hb listed off ok n
    rw [Conifer.run] at hc
    dsimp only at hc
    split at hc
    · exact ih listed off x hc
    rw [Bool.and_eq_true] at hc
    let i := ws.length/2
    have hw : w ∈ ws.take i ++ ws.drop i := by rw [List.take_append_drop]; exact listed
    rcases List.mem_append.mp hw with a|a
    · have e : ws.take i ⊆ ws := List.take_subset i ws
      exact ih a (fun v hv => off v (e hv)) (descend e x) hc.1
    have e : ws.drop i ⊆ ws := List.drop_subset i ws
    exact ih a (fun v hv => off v (e hv)) (descend e x) hc.2

end Grid.Joint.Forest

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

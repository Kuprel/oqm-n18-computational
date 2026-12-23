import N18.Radial.ChartMidMeridianLanternVerify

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


theorem accept_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hn : ∀ i j, 0 ≤ K i j)
    (hk : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    {ws : List Lantern.Tariff} (listed : w ∈ ws)
    (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    {n steps : ℕ} (hc : accept U g r d ws n steps = true) : False := by
  have hm := verify h k hv he hw ha ho hu hb listed off n steps
  have e := Lantern.assessed hc listed
  unfold Lantern.check Route.finish at e
  exact Main.pay_stop h k (Bool.and_eq_true _ _ |>.mp hv).1 hw ha hu hn hb hk hz hm.1 hm.2.1 e

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1)
    {U : TinyNative.Cells} {g : Base} {r : TinyNative.Delta.Rates}
    {d : Plan} {w : Axis → ℚ} {n steps : ℕ}
    (h : Setup g (Scenario.inner hp ht hq).T)
    (k : Prepared r (Scenario.inner hp ht hq))
    (hv : d.valid = true) (hu : (Scenario.inner hp ht hq).T.k ≤ d.u)
    (he : Inside (Scenario.inner hp ht hq).T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (hf : FreeBound (Scenario.inner hp ht hq).T (Bank.both (interpolation p) highPairs)
      (fun i => (w i:ℝ)))
    (hb : ∀ i j, Bank.both (interpolation p) highPairs i j ≤ (U i j:ℝ))
    {ws : List Lantern.Tariff} (listed : w ∈ ws)
    (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    (hc : accept U g r d ws n steps = true)
    {E : Set Frame} (hE : Shape E) : Offers.paid hp hq ht E := by
  let Q := Scenario.inner hp ht hq
  let K := Bank.both (interpolation p) highPairs
  have hk : ∀ i j, K i j = K j i := fun _ _ => add_comm _ _
  have hn := Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1
  have hz : ∀ i j, live i = false → live j = false → K i j = 0 :=
    fun _ _ e f => inactive_both source_high e f _
  refine Tiny.by_trim_inner hp hq ht hk (fun _ _ => le_rfl) ?_ hE
  intro A ha
  have hh := hf.charge (Q := Q) hk (fun i j a b => hz i j (partner_dead a) (partner_dead b)) ha
  exact accept_ok h k hv he hw hh (fun _ hx => hx.2)
    (fun x _ _ _ => (Q.T.xi_range x.1.1).2.trans hu)
    hb hn hk hz listed off hc

end Grid.Joint.Sharing

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

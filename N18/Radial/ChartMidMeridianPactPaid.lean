import N18.Radial.ChartMidMeridianPactFinish

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 260000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Pledge
open Pole Minted Lantern Shore Park


def accept (U U₁ : TinyNative.Cells) (g g₁ : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (t : Boost) (ws xs : List Lantern.Tariff) (n : ℕ) :=
  let bank := Mint.board Pole.tariff U
  let s := FastMint.loop bank Wing.capacity (stored g r d) (fun _ => 0) 0
  let q := Conifer.apply bank (rat g.c.a) (rat g.c.b) ws s t.n
  resume (Mint.board Pole.tariff U₁) U₁ g₁ r d.u d.ss t.level n q
    (survivors bank g r d.leg q) xs

theorem accept_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U U₁ : TinyNative.Cells}
    {g g₁ : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}
    (h : Setup g Q.T) (h₁ : Setup g₁ Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hb₁ : ∀ i j, K i j ≤ (U₁ i j:ℝ))
    (hn : ∀ i j, 0 ≤ K i j)
    (hk : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    {tune : Boost} {ws xs : List Lantern.Tariff} (sub : xs ⊆ ws) (listed : w ∈ xs)
    (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    {n : ℕ} (hc : accept U U₁ g g₁ r d tune ws xs n = true) : False := by
  let s := FastMint.loop (Mint.board Pole.tariff U) Wing.capacity (stored g r d) (fun _ => 0) 0
  have hs : Forest.Good Q g r d K A ws s := by
    have e := FastMint.loop_ok (Mint.board Pole.tariff U) Wing.capacity (stored g r d) (fun _ => 0) 0
    refine ⟨e.1,?_⟩
    unfold s
    rw [e.2,PlainMint.loop]
    exact init hv (Sharing.loosen (Lantern.upper (sub listed)) ha)
  have ok := Forest.apply_ok h k hv he ha ho hu hb (sub listed) off hs tune.n
  exact resume_ok h h₁ k hv he ha ho hu hb hb₁ hn hk hz listed
    (fun v hx => off v (sub hx)) (Forest.descend sub ok) (t := tune.level) (n := n) hc

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1)
    {U U₁ : TinyNative.Cells} {g g₁ : Base} {r : TinyNative.Delta.Rates}
    {d : Plan} {w : Axis → ℚ} {n : ℕ}
    (h : Setup g (Scenario.inner hp ht hq).T)
    (h₁ : Setup g₁ (Scenario.inner hp ht hq).T)
    (k : Prepared r (Scenario.inner hp ht hq))
    (hv : d.valid = true) (hu : (Scenario.inner hp ht hq).T.k ≤ d.u)
    (he : Inside (Scenario.inner hp ht hq).T d.maxLeg)
    (hf : FreeBound (Scenario.inner hp ht hq).T (Bank.both (interpolation p) highPairs)
      (fun i => (w i:ℝ)))
    (hb : ∀ i j, Bank.both (interpolation p) highPairs i j ≤ (U i j:ℝ))
    (hb₁ : ∀ i j, Bank.both (interpolation p) highPairs i j ≤ (U₁ i j:ℝ))
    {tune : Boost} {ws xs : List Lantern.Tariff} (sub : xs ⊆ ws) (listed : w ∈ xs)
    (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    (hc : accept U U₁ g g₁ r d tune ws xs n = true)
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
  exact accept_ok h h₁ k hv he hh (fun _ hx => hx.2)
    (fun x _ _ _ => (Q.T.xi_range x.1.1).2.trans hu)
    hb hb₁ hn hk hz sub listed off hc

end Grid.Joint.Pledge

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

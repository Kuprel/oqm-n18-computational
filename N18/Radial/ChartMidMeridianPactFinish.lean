import N18.Radial.ChartMidMeridianPactRun
import N18.Radial.ChartMidMeridianParkStart

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 150000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Pledge
open Pole Minted Lantern Park



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

open Shore

@[noinline] def resume (bank : Mint.Board) (U : TinyNative.Cells)
    (g : Base) (r : TinyNative.Delta.Rates) (height : ℚ) (ss : List Fence)
    (t : Fence → ℕ) (n : ℕ) (s : Tally.State)
    (bs : List Tiny.Focus.Patch) (ws : List Lantern.Tariff) :=
  let next := ss.map (revise t)
  reaches height 0 next &&
    Pact.run U bank (Pact.ledger U (bs.map (Side.Bond.piece g r)))
      (rat g.c.a) (rat g.c.b) (discounted ws s) (Park.start g r next bs s) n

theorem valid_active {W : Tiny.Focus.Walk} {q : Axis → ℚ} {U : Tiny.Focus.Leg → ℚ}
    (g : Base) (r : TinyNative.Delta.Rates) (hw : reached W U = true) :
    ∀ B ∈ Side.Cove.active g r q W, B.Good := by
  intro B hb
  exact B.good hw (List.mem_filter.mp (List.mem_filter.mp hb).1).1

theorem residual_active {q : Axis → ℚ} {u : Axis → ℚ} {B : Set Table}
    (h : Setup g Q.T) (k : Prepared r Q) (hw : reached d.leg d.maxLeg = true)
    (he : Inside Q.T d.maxLeg) (hm : masses B = masses A)
    (off : ∀ i, Tiny.partner i → u i = 0)
    (hp : ∀ i, Tiny.quote K (masses A) i ≤ (q i:ℝ)) :
    Side.Bond.Safe Q (fun i => (global [u] i:ℝ)) (Tiny.quote K (masses B))
      (Side.Cove.active g r q d.leg) := by
  have hz : ∀ i, Tiny.partner i → global [u] i = 0 :=
    Lantern.zero (fun v hv => (List.mem_singleton.mp hv).symm ▸ off)
  rw [hm]
  exact Side.Bond.trim h k hw he (fun i hi => by rw [hz i hi,Rat.cast_zero]) hp

theorem resume_ok
    {U₁ : TinyNative.Cells} {g₁ : Base} (h : Setup g Q.T) (h₁ : Setup g₁ Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (hb₁ : ∀ i j, K i j ≤ (U₁ i j:ℝ))
    (hn : ∀ i j, 0 ≤ K i j)
    (hk : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    {ws : List Lantern.Tariff} (listed : w ∈ ws)
    (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    {s : Tally.State} (ok : Forest.Good Q g r d K A ws s) {t : Fence → ℕ}
    {n : ℕ} (hc : resume (Mint.board Pole.tariff U₁) U₁ g₁ r d.u d.ss t n s
      (survivors (Mint.board Pole.tariff U) g r d.leg s) ws = true) :
    False := by
  simp only [resume,Bool.and_eq_true] at hc
  have hr : (Firth.short d d.u (d.ss.map (revise t))).valid = true :=
    (Bool.and_eq_true _ _).mpr ⟨hc.1,((Bool.and_eq_true _ _).mp hv).2⟩
  have good := Sharing.narrow (Lantern.upper listed) ok.2
  obtain ⟨B,sub,hm,ha'⟩ := Signed.replace h hv ha hu listed off good
  let u := discounted ws s
  have off' : ∀ i, Tiny.partner i → u i = 0 := Signed.zero off _
  obtain ⟨hs,z⟩ := start_good h h₁ k hv he ok hc.1 hm ha off' hb
  have hw : reached d.leg d.maxLeg = true := ((Bool.and_eq_true _ _).mp hv).2
  let p := (Mint.quote (Mint.board Pole.tariff U) s.bound.get).get
  let zs := survivors (Mint.board Pole.tariff U) g r d.leg s
  have hg : ∀ D ∈ zs, D.Good := valid_active (q := p) g r hw
  have hf := residual_active (d:=d) (q:=p) h k hw he hm off' (mint_priced ha hb ok.2.1)
  exact Pledge.check (s:= Park.start g₁ r (d.ss.map (revise t)) zs s) (n:=n) (K := K) (A := B) (g := g₁) (w := u) (U := U₁) (zs := zs) h₁ k hr ha' (fun x hx => ho x (sub hx))
    (fun x hx => hu x (sub hx)) hb₁ hn hk hz off' hg hf hs z hc.2

end Grid.Joint.Pledge

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartMidMeridianShoreCoverage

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
namespace Grid.Joint.Shore
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

def start (g : Base) (r : TinyNative.Delta.Rates) (ss : List Fence) (s : Tally.State) :
    Tally.State := {s with main := Locker.start (selected g r (Tally.view s).main ss)}

def discounted (ws : List Lantern.Tariff) (s : Tally.State) :=
  Signed.rebate ws (Signed.factor (Tally.view s).main)

theorem start_good {ws : List Lantern.Tariff} {s : Tally.State} {t : Fence → ℕ}
    (h : Setup g Q.T) (hv : d.valid = true)
    (ok : Forest.Good Q g r d K A ws s) (hs : reaches d.u 0 (d.ss.map (revise t)) = true)
    {B : Set Table} (hm : masses B = masses A) :
    Forest.Good Q g r (Firth.short d d.u (d.ss.map (revise t))) K B [discounted ws s]
      (start g r (d.ss.map (revise t)) s) := by
  have ho := Sharing.narrow (cut_le ws (Tally.view s).main) ok.2
  refine ⟨⟨Locker.valid_start _,ok.1.2⟩,?_,?_,?_⟩
  · rw [hm]
    exact ok.2.1
  · rw [hm]
    simp only [Tally.view,start,Locker.cells_start,Firth.short]
    exact retained h ((Bool.and_eq_true _ _).mp hv).1 hs ho.2.1
  rw [hm]
  exact ok.2.2.2

@[noinline] def resume (bank : Mint.Board) (U : TinyNative.Cells)
    (g : Base) (r : TinyNative.Delta.Rates) (n : ℕ) (height : ℚ) (ss : List Fence)
    (t : Fence → ℕ) (ns : List ℕ) (s : Tally.State) (ws : List Lantern.Tariff) :=
  let a := rat g.c.a
  let b := rat g.c.b
  let q := Conifer.apply bank a b ws s n
  let next := ss.map (revise t)
  reaches height 0 next &&
    Conifer.run bank U a b ns (start g r next q) [discounted ws q]

theorem resume_ok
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
    {s : Tally.State} (ok : Forest.Good Q g r d K A ws s) {t : Fence → ℕ}
    {n : ℕ} {ns : List ℕ} (hc : resume (Mint.board Pole.tariff U) U g r n d.u d.ss t ns s ws = true) :
    False := by
  have hq := Forest.apply_ok h k hv he ha ho hu hb listed off ok n
  simp only [resume,Bool.and_eq_true] at hc
  have hr : (Firth.short d d.u (d.ss.map (revise t))).valid = true :=
    (Bool.and_eq_true _ _).mpr ⟨hc.1,((Bool.and_eq_true _ _).mp hv).2⟩
  have good := Sharing.narrow (Lantern.upper listed) hq.2
  obtain ⟨B,sub,hm,ha'⟩ := Signed.replace h hv ha hu listed off good
  let q := Conifer.apply (Mint.board Pole.tariff U) (rat g.c.a) (rat g.c.b) ws s n
  let u := discounted ws q
  have off' : ∀ a ∈ ([u] : List Lantern.Tariff), ∀ i, Tiny.partner i → a i = 0 := by
    intro a hx
    rw [List.mem_singleton.mp hx]
    exact Signed.zero off _
  exact Forest.run_ok h k hr he ha' (fun x hx => ho x (sub hx))
    (fun x hx => hu x (sub hx)) hb hn hk hz (List.mem_singleton_self u) off'
    (start_good h hv hq hc.1 hm) hc.2

end Grid.Joint.Shore
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

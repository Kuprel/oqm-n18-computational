import N18.Radial.ChartMidMeridianSignedSub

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
namespace Grid.Joint.Signed
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

open Firth

theorem revive_good {ws : List Lantern.Tariff} {s : Tally.State} {v : ℚ} {ss : List Fence}
    (ok : Forest.Good Q g r d K A ws s) (hs : reaches v 0 ss = true)
    {B : Set Table} (hm : masses B = masses A) (u : Lantern.Tariff) :
    Forest.Good Q g r (short d v ss) K B [u] (revive g r ss s) := by
  refine ⟨⟨Locker.valid_start _,ok.1.2⟩,?_,?_,?_⟩
  · rw [hm]
    exact ok.2.1
  · simp only [Tally.view,revive,Locker.cells_start,short,primary_eq]
    exact Main.init hs
  rw [hm]
  exact ok.2.2.2

@[noinline] def resume (bank : Mint.Board) (U : TinyNative.Cells)
    (g : Base) (r : TinyNative.Delta.Rates) (n : ℕ) (v : ℚ) (ss : List Fence)
    (ns : List ℕ) (s : Tally.State) (ws : List Lantern.Tariff) :=
  let a := rat g.c.a
  let b := rat g.c.b
  let q := Conifer.apply bank a b ws s n
  decide (0 ≤ v) && reaches v 0 ss && below v (Tally.view q).main &&
    Conifer.run bank U a b ns (revive g r ss q) [rebate ws (factor (Tally.view q).main)]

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
    {s : Tally.State} (ok : Forest.Good Q g r d K A ws s) {v : ℚ} {ss : List Fence}
    {n : ℕ} {ns : List ℕ} (hc : resume (Mint.board Pole.tariff U) U g r n v ss ns s ws = true) :
    False := by
  have hq := Forest.apply_ok h k hv he ha ho hu hb listed off ok n
  simp only [resume,Bool.and_eq_true] at hc
  have hr : (short d v ss).valid = true :=
    (Bool.and_eq_true _ _).mpr ⟨hc.1.1.2,((Bool.and_eq_true _ _).mp hv).2⟩
  have ht := height (Sharing.loosen (Lantern.upper listed) ha)
    hu hq.2 (of_decide_eq_true hc.1.1.1) hc.1.2
  have good := Sharing.narrow (Lantern.upper listed) hq.2
  obtain ⟨B,sub,hm,ha'⟩ := replace h hv ha hu listed off good
  let q := Conifer.apply (Mint.board Pole.tariff U) (rat g.c.a) (rat g.c.b) ws s n
  let u := rebate ws (factor (Tally.view q).main)
  have off' : ∀ a ∈ ([u] : List Lantern.Tariff), ∀ i, Tiny.partner i → a i = 0 := by
    intro a hx
    rw [List.mem_singleton.mp hx]
    exact zero off _
  exact Forest.run_ok h k hr he ha' (fun x hx => ho x (sub hx))
    (fun x hx => ht x (sub hx)) hb hn hk hz (List.mem_singleton_self u) off'
    (revive_good hq hc.1.1.2 hm u) hc.2

end Grid.Joint.Signed
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

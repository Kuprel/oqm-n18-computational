import N18.Radial.ChartMidMeridianFirthReset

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
namespace Grid.Joint.Firth
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

@[noinline] def resume (bank : Mint.Board) (U : TinyNative.Cells)
    (g : Base) (r : TinyNative.Delta.Rates) (n : ℕ) (v : ℚ) (ss : List Fence)
    (ns : List ℕ) (s : Tally.State) (ws : List Lantern.Tariff) :=
  let a := rat g.c.a
  let b := rat g.c.b
  let q := Conifer.apply bank a b ws s n
  decide (0 ≤ v) && reaches v 0 ss && below v (Tally.view q).main &&
    Conifer.run bank U a b ns (revive g r ss q) ws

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
  exact Forest.run_ok h k hr he ha ho ht hb hn hk hz listed off
    (restore hq hc.1.1.2) hc.2

end Grid.Joint.Firth
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

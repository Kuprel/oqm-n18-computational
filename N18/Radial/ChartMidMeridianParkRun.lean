import N18.Radial.ChartMidMeridianPark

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
namespace Grid.Joint.Park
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
    {s : Route.State} (ok : Valid Q g r d w K A s) (n : ℕ) :
    Valid Q g r d w K A (Lantern.plain (Mint.board Pole.tariff U) (rat g.c.a) (rat g.c.b) w s n) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [Lantern.plain]
    exact step h k hv hw ha ho hu hb ih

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
    {s : Tally.State} (st : Tally.Valid s)
    (ok : Valid Q g r d (global [w]) K A (Tally.view s)) {n : ℕ}
    (hc : Conifer.run (Mint.board Pole.tariff U) U (rat g.c.a) (rat g.c.b) [n] s [w] = true) :
    False := by
  have hw : ∀ i, Tiny.partner i → global [w] i = 0 :=
    Lantern.zero (fun v hv => (List.mem_singleton.mp hv).symm ▸ off)
  have hq := Sharing.loosen (Lantern.upper (List.mem_singleton_self w)) ha
  obtain ⟨_,j,e⟩ := Conifer.apply_eq (Mint.board Pole.tariff U)
    (rat g.c.a) (rat g.c.b) [w] st n
  have hs := advance h k hv hw hq ho hu hb ok j
  rw [← e] at hs
  rw [Conifer.run] at hc
  dsimp only at hc
  rw [if_pos (by rfl),Conifer.run,Conifer.finish_eq,Route.finish] at hc
  exact Main.pay_stop h k ((Bool.and_eq_true _ _).mp hv).1 hw hq hu
    hn hb hk hz hs.1 hs.2.1 hc

open Shore

theorem retained {g₁ : Base} {k : Fence → ℕ} {cs : List Balance.Cell} {v : Axis → ℝ}
    (h : Setup g Q.T) (h₁ : Setup g₁ Q.T) (hs : reaches d.u 0 d.ss = true)
    (hr : reaches d.u 0 (d.ss.map (revise k)) = true)
    (ok : Main.Valid Q g r w d.ss d.u v cs) :
    Main.Valid Q g₁ r w (d.ss.map (revise k)) d.u v
      (selected g₁ r cs (d.ss.map (revise k))) := by
  rw [selected_eq]
  refine ⟨_,rfl,fun _ h => (List.mem_filter.mp h).1,?_⟩
  obtain ⟨ps,eq,sub,cover⟩ := ok
  intro x hx
  obtain ⟨p,hp,hy,hl⟩ := cover x hx
  obtain ⟨q,hq,he,hz,hq'⟩ := shift hr (sub hp) hx.1 hy hl
  refine ⟨q,List.mem_filter.mpr ⟨hq,?_⟩,hz,hq'⟩
  have hc : stamp g r p ∈ cs := eq.symm ▸ List.mem_map_of_mem hp
  exact check_ok hc he (seen h (plots hs (sub hp)).1 hy) (seen h₁ (plots hr hq).1 hz)

end Grid.Joint.Park

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

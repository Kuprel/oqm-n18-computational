import N18.Radial.ChartMidMeridianShoreFilter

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

open Signed

def revise (k : Fence → ℕ) (f : Fence) : Fence := {f with n := k f}

theorem shift {T : Tilt} {ss : List Fence} {k : Fence → ℕ} {u : ℚ} {x : Table}
    {p : Plot} (hs : reaches u 0 (ss.map (revise k)) = true) (hp : p ∈ panels ss)
    (hx : x ∈ window T u) (hy : x ∈ patch T p)
    (hl : p.l < p.b.ring.y T x.1.1) :
    ∃ q ∈ panels (ss.map (revise k)), q.l = p.l ∧ x ∈ patch T q ∧
      q.l < q.b.ring.y T x.1.1 := by
  obtain ⟨f,hf,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  obtain ⟨n,hg,hθ⟩ := Dyadic.index (k f) (rect_range T.rot x.1.1).2
  have hk := List.mem_map_of_mem (f := revise k) hf
  refine ⟨⟨⟨root,k f,n⟩,f.l,f.u⟩,
    List.mem_flatMap.mpr ⟨_,hk,List.mem_map.mpr ⟨n,List.mem_range.mpr hg,rfl⟩⟩,rfl,?_,hl⟩
  exact panel_mem (B:=⟨root,k f,n⟩) (reaches_mem hs le_rfl hk).2
    ⟨hx.1,hy.1.1.2.1,hθ⟩ hx.2.1 hl

theorem retained {k : Fence → ℕ} {cs : List Balance.Cell} {v : Axis → ℝ}
    (h : Setup g Q.T) (hs : reaches d.u 0 d.ss = true)
    (hr : reaches d.u 0 (d.ss.map (revise k)) = true)
    (ok : Main.Valid Q g r w d.ss d.u v cs) :
    Main.Valid Q g r w (d.ss.map (revise k)) d.u v
      (selected g r cs (d.ss.map (revise k))) := by
  rw [selected_eq]
  refine ⟨_,rfl,fun _ h => (List.mem_filter.mp h).1,?_⟩
  obtain ⟨ps,eq,sub,cover⟩ := ok
  intro x hx
  obtain ⟨p,hp,hy,hl⟩ := cover x hx
  obtain ⟨q,hq,he,hz,hq'⟩ := shift hr (sub hp) hx.1 hy hl
  refine ⟨q,List.mem_filter.mpr ⟨hq,?_⟩,hz,hq'⟩
  have hc : stamp g r p ∈ cs := eq.symm ▸ List.mem_map_of_mem hp
  exact check_ok hc he (seen h (plots hs (sub hp)).1 hy) (seen h (plots hr hq).1 hz)

theorem cut_le (ws : List Lantern.Tariff) (cs : List Balance.Cell) (i : Axis) :
    global [Signed.rebate ws (Signed.factor cs)] i ≤ global ws i := by
  have hn (j : Axis) : 0 ≤ global ws j := Conifer.larger (List.nil_subset ws) j
  have p : global (ws.map Signed.pair) i ≤ Signed.pair (global ws) i := by
    have ge (ys : List Lantern.Tariff) (hs : ys ⊆ ws) :
        global (ys.map Signed.pair) i ≤ Signed.pair (global ws) i := by
      induction ys with
      | nil => exact add_nonneg (hn _) (hn _)
      | cons w ys ih =>
        change max (Signed.pair w i) (global (ys.map Signed.pair) i) ≤ _
        have e := Lantern.upper (hs (List.mem_cons_self ..))
        exact max_le (add_le_add (e _) (e _)) (ih (fun _ h => hs (List.mem_cons_of_mem _ h)))
    exact ge ws (List.Subset.refl _)
  refine max_le ?_ (hn _)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (le_max_left ..) (by norm_num)) (sub_nonpos.mpr p))

end Grid.Joint.Shore
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

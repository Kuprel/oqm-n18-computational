import N18.Radial.ChartLatitudeMeridianIteration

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

theorem cover_above (T : Tilt) {ss : List Fence} {u : ℚ} (hs : reaches u 0 ss = true)
    {x : Table} (hx : x ∈ window T u) : ∃ p ∈ panels ss, x ∈ patch T p ∧ p.l < p.b.ring.y T x.1.1 := by
  have he : root.y T x.1.1 ∈ Ioc ((0:ℚ):ℝ) u := by
    rw [Rat.cast_zero,root_height]
    exact hx.2.2
  obtain ⟨s,h,v⟩ := reaches_hit hs he
  obtain ⟨j,hj,hθ⟩ := Dyadic.index s.n (rect_range T.rot x.1.1).2
  refine ⟨⟨⟨root,s.n,j⟩,s.l,s.u⟩,List.mem_flatMap.mpr
    ⟨s,h,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩,?_,v.1⟩
  exact panel_mem (B:=⟨root,s.n,j⟩) (reaches_mem hs le_rfl h).2
    ⟨hx.1,⟨v.1.le,v.2⟩,hθ⟩ hx.2.1 v.1


def cleared (g : Base) (r : TinyNative.Delta.Rates) (ss : List Fence)
    (p w : Axis → ℚ) (s : ℚ) :=
  (panels ss).all fun z =>
    decide ((prepare g r z.b z.l z.u).limit Pole.Native.table p w s ≤ z.l)

theorem cleared_ok {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {ss : List Fence} {u : ℚ} {p w : Axis → ℚ} {s : ℚ}
    (h : Setup g Q.T) (k : Prepared r Q) (hs : reaches u 0 ss = true)
    (hc : cleared g r ss p w s = true) {x : Table} (hx : x ∈ window Q.T u) :
    bill mark (fun i => (p i:ℝ)) x ≤ Q.residual (fun i => (w i:ℝ)) x := by
  obtain ⟨z,hz,ha,hb⟩ := cover_above Q.T hs hx
  obtain ⟨hg,hn,hl⟩ := plots hs hz
  have hm := of_decide_eq_true (List.all_eq_true.mp hc z hz)
  by_contra! hf
  exact hb.not_ge ((thin h k hg hn hl ha hf.le s).trans (Rat.cast_le.mpr hm))

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

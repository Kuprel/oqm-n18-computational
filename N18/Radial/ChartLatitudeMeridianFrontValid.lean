import N18.Radial.ChartLatitudeMeridianFrontStep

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
namespace Grid.Main
open Pole

def area (Q : Scenario) (w : Axis → ℚ) (u : ℚ) (v : Axis → ℝ) :=
  sublevel (window Q.T u) (Q.residual (fun i => (w i:ℝ))) v

def Valid (Q : Scenario) (g : Base) (r : TinyNative.Delta.Rates) (w : Axis → ℚ)
    (ss : List Fence) (u : ℚ) (v : Axis → ℝ) (zs : List Balance.Cell) : Prop :=
  ∃ ps : List Plot, zs = ps.map (stamp g r) ∧ ps ⊆ panels ss ∧
    ∀ x ∈ area Q w u v, ∃ z ∈ ps, x ∈ patch Q.T z ∧ z.l < z.b.ring.y Q.T x.1.1

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {ss : List Fence}
  {u : ℚ} {p w : Axis → ℚ} {v : Axis → ℝ} {zs : List Balance.Cell}

theorem init (hs : reaches u 0 ss = true) :
    Valid Q g r w ss u v ((panels ss).map (stamp g r)) :=
  ⟨panels ss,rfl,List.Subset.refl _,fun _ hx => cover_above Q.T hs hx.1⟩

theorem keep (h : Setup g Q.T) (k : Prepared r Q) (hs : reaches u 0 ss = true)
    (ok : Valid Q g r w ss u v zs) (hp : ∀ i, v i ≤ (p i:ℝ)) :
    Valid Q g r w ss u v (Front.keep (coupon g p w) zs) := by
  obtain ⟨ps,rfl,sub,hc⟩ := ok
  rw [Front.keep,List.filter_map]
  refine ⟨_,rfl,fun _ hz => sub (List.mem_filter.mp hz).1,?_⟩
  intro x hx
  obtain ⟨z,hz,ha,hl⟩ := hc x hx
  obtain ⟨hg,hn,hl'⟩ := plots hs (sub hz)
  have b := narrow h k hg hn hl' ha (hx.2.trans (bill_mono hp x))
  refine ⟨z,List.mem_filter.mpr ⟨hz,?_⟩,ha,hl⟩
  exact decide_eq_true (Rat.cast_lt.mp (hl.trans_le b))

theorem step_ok (h : Setup g Q.T) (k : Prepared r Q) (hs : reaches u 0 ss = true)
    (ok : Valid Q g r w ss u v zs) (hp : ∀ i, v i ≤ (p i:ℝ)) :
    Valid Q g r w ss u v (Front.step (coupon g p w) zs).2 := by
  rw [front_step]
  exact keep h k hs ok hp

end Grid.Main
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

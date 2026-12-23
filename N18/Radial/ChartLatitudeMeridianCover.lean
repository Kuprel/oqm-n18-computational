import N18.Radial.ChartLatitudeMeridianEstimate
import N18.Radial.ChartTinyArchRoad
import N18.Radial.ChartLatitudeFluxProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

namespace LatitudeBand
open Arch

def root : Ring := ⟨.axis,true,true⟩

theorem root_height (T : Tilt) (R : Frame) : root.y T R = T.xi R := by
  simp only [root,Ring.y,Circle.root,sign,if_true,Rat.cast_zero,sub_zero,one_mul]

def panels (ss : List Fence) := ss.flatMap fun s =>
  (List.range (2^s.n)).map fun j => Plot.mk ⟨root,s.n,j⟩ s.l s.u

def patch (T : Tilt) (p : Plot) := (panel T p.b p.l p.u).cut 1

def window (T : Tilt) (u : ℚ) := {x : Table |
  primary x ∧ Interior x.1.1 ∧ 0 < T.xi x.1.1 ∧ T.xi x.1.1 ≤ u}

theorem cover (T : Tilt) {ss : List Fence} {u : ℚ} (hs : reaches u 0 ss = true)
    {x : Table} (hx : x ∈ window T u) : ∃ p ∈ panels ss, x ∈ patch T p := by
  have he : root.y T x.1.1 ∈ Ioc ((0:ℚ):ℝ) u := by
    rw [Rat.cast_zero,root_height]
    exact hx.2.2
  obtain ⟨s,h,v⟩ := reaches_hit hs he
  obtain ⟨j,hj,hθ⟩ := Dyadic.index s.n (rect_range T.rot x.1.1).2
  refine ⟨⟨⟨root,s.n,j⟩,s.l,s.u⟩,List.mem_flatMap.mpr
    ⟨s,h,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩,?_⟩
  exact panel_mem (B:=⟨root,s.n,j⟩) (reaches_mem hs le_rfl h).2
    ⟨hx.1,⟨v.1.le,v.2⟩,hθ⟩ hx.2.1 v.1

theorem plots {ss : List Fence} {u : ℚ} (hs : reaches u 0 ss = true)
    {p : Plot} (hp : p ∈ panels ss) : p.b.good ∧ (directions p.b).north = true ∧ 0 ≤ p.l := by
  obtain ⟨s,h,b⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
  exact ⟨List.mem_range.mp hj,rfl,(reaches_mem hs le_rfl h).1⟩

end LatitudeBand


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

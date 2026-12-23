import N18.Radial.ChartTinyFocusCoordinates
import N18.Radial.ChartTinyArchRoute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta

structure Patch where
  L : Leg
  F : Fence
  j : ℕ

abbrev Walk := Leg → List Fence

def pieces (W : Walk) := Leg.all.flatMap fun L => (W L).flatMap fun F =>
  (List.range (2^F.n)).map fun j => Patch.mk L F j

def reached (W : Walk) (U : Leg → ℚ) :=
  Leg.all.all fun L => reaches (U L) 0 (W L)

def Inside (T : Tilt) (U : Leg → ℚ) :=
  ∀ L ∈ Leg.all, ∀ x ∈ L.live T, L.y T x.1.1 ≤ U L

theorem limit_inside (T : Tilt) : Inside T Leg.limit :=
  fun L hL _ h => (L.y_mem hL h).2

def remaining (T : Tilt) :=
  {x : Table | ¬primary x ∧ x ∉ removed T ∧ Interior x.1.1}

namespace Patch

variable (B : Patch)

def panel : Panel := ⟨B.L.ring,B.F.n,B.j⟩

def slab : Slab := ⟨B.L,B.F.l,B.F.u,B.panel.sector.α,B.panel.sector.β,B.panel.sector.ord⟩

def band := Arch.directions B.panel

def Good := B.L ∈ Leg.all ∧ B.panel.good ∧ 0 ≤ B.F.l ∧ B.F.l < B.F.u

theorem good {W : Walk} {U : Leg → ℚ} (hw : reached W U = true) (h : B ∈ pieces W) :
    B.Good := by
  obtain ⟨L,hL,g⟩ := List.mem_flatMap.mp h
  obtain ⟨F,hF,f⟩ := List.mem_flatMap.mp g
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp f
  exact ⟨hL,List.mem_range.mp hj,Arch.reaches_mem (List.all_eq_true.mp hw _ hL) le_rfl hF⟩

theorem cover {T : Tilt} {W : Walk} {U : Leg → ℚ} (hw : reached W U = true)
    (hu : Inside T U) {x : Table} (hx : x ∈ remaining T) :
    ∃ B ∈ pieces W, x ∈ B.slab.points T := by
  obtain ⟨L,hL,h⟩ := Leg.cover hx.1 hx.2.1
  have g : L.y T x.1.1 ∈ Ioc ((0:ℚ):ℝ) (U L) := by
    rw [Rat.cast_zero]; exact ⟨(L.y_mem hL h).1,hu _ hL _ h⟩
  obtain ⟨F,hF,hy⟩ := Arch.reaches_hit (List.all_eq_true.mp hw L hL) g
  obtain ⟨j,hj,hθ⟩ := Dyadic.index F.n (rect_range (T.starRotation L.choice) x.1.1).2
  exact ⟨⟨L,F,j⟩,List.mem_flatMap.mpr ⟨L,hL,List.mem_flatMap.mpr ⟨F,hF,
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩⟩,h,hx.2.2,hy,hθ⟩

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

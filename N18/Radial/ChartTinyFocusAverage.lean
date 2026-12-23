import N18.Radial.ChartTinyFocusPeriodic

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

theorem major_mean {A : Set Table} (s b : Bool) (S : Strip)
    {l u : ℝ} {L : ℚ} {w : Fast.Word} {a : Arc} {P : Vane.Pane} {G : Position}
    (hl : l ≤ u) (hu : u-l = L) (hw : w.interval.Holds S.k⁻¹)
    (hc : Arch.Calibrated a S.α S.β) (i : Axis)
    (h : ∀ x ∈ A, ∃ R ∈ S.band l u, x = tag s b R ∧ Interior R ∧ Bound P s b R ∧
      G.f.interval.Holds (rect S.D R).1 ∧ G.z.interval.Holds (Hats.height R)) :
    Major A (mark i) (Shifted.mean P (Shifted.moments G a w L) i:ℝ) := by
  have hn : (0:ℝ) ≤ Shifted.radial P i := by
    rw [Shifted.radial,Rat.cast_max,Rat.cast_zero]
    exact le_max_left ..
  rw [Shifted.mean,Rat.cast_mul]
  refine periodic_cells s b S hl hu hw hc (ratios G.f G.z) (Arch.bounds_ok _ _) _ hn ?_
  intro x hx
  obtain ⟨R,hr,rfl,hR,hp,hf,hz⟩ := h x hx
  exact ⟨R,hr,rfl,(radial_le hp hR i).trans
    (mul_le_mul_of_nonneg_left (angular_shift (f := G.f) (z := G.z) hR hf hz _) hn)⟩

theorem major_captured {A : Set Table} (s b : Bool) (S : Strip)
    {l u : ℝ} {L : ℚ} {w : Fast.Word} {a : Arc} {G : Position}
    (hl : l ≤ u) (hu : u-l = L) (hw : w.interval.Holds S.k⁻¹)
    (hc : Arch.Calibrated a S.α S.β) (i : Axis)
    (h : ∀ x ∈ A, ∃ R ∈ S.band l u, x = tag s b R ∧ Interior R ∧ Captured S.D R G) :
    Major A (mark i) (Shifted.mean (Shifted.rectangle Pole.Native.table s b G)
      (Shifted.moments G a w L) i:ℝ) := by
  refine major_mean s b S hl hu hw hc i ?_
  intro x hx
  obtain ⟨R,hr,rfl,hR,v⟩ := h x hx
  exact ⟨R,hr,rfl,hR,v.bound s b,v.f,v.z⟩

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartFirstCutChord

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Slices
open Mesh Box First Fixed


variable {F : Jet} {A : Four → Fixed.Series.Enclosure} {B : Four → Interval}
    {m : Four → ℤ} {k n : ℕ} {x y a b : ℝ}

/-- A minorant for a narrow angular slice, using all four original signed values. -/
theorem signed_slice (hf : F.Smooth) (ha : ∀ j, (A j).Contains F)
    (hb : ∀ j, (B j).Holds (F.val (Box.vertex j)))
    (hm : ∀ j : Four, m j ≤ lowerWord (B j) (A j) 0)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hn : 0 < n) (part : Within k n y)
    (p : a ∈ Icc (0:ℝ) 1) (q : b ∈ Icc (0:ℝ) 1) :
    bilinear a b
      (real (Fast.Refine.Cuts.floorAt k n fun w => m (w,false,false)))
      (real (Fast.Refine.Cuts.floorAt k n fun w => m (w,false,true)))
      (real (Fast.Refine.Cuts.floorAt k n fun w => m (w,true,false)))
      (real (Fast.Refine.Cuts.floorAt k n fun w => m (w,true,true))) ≤
      F.val (make x y a b) := by
  have z : ∀ j, real ((B j).a - 0) ≤ F.val (Box.vertex j) := by
    intro j
    rw [sub_zero]
    exact (hb j).1
  have h := signed_lower (B:=B) (loss:=fun _ => 0) (m:=m) hf ha z hm
  have u := h.bound hx hy p q
  rw [stencil,Mix.prod_comm] at u
  simp only [Mix.pair_value] at u
  apply le_trans _ u
  have e (j : Pair) := floor_ok (fun w => m (w,j)) hn part hx
  exact blend_mono p (blend_mono q (e _) (e _)) (blend_mono q (e _) (e _))

end Chart.First.Slices
end
end N18.Interpolation.LabelLaw.Ball

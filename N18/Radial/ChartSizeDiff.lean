import N18.Radial.ChartSizes

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


namespace Sizes

theorem delta {a b : ℝ} (i : Pair) (h : a ≤ b)
    {v w : Point} (hv : v ∈ cube Pair) (hw : w ∈ cube Pair) :
    |(Jet.affine i a b).val w - (Jet.affine i a b).val v| ≤ b-a := by
  have p := Mesh.between h (show v i ∈ Icc (0:ℝ) 1 from ⟨hv.1 _,hv.2 _⟩)
  have q := Mesh.between h (show w i ∈ Icc (0:ℝ) 1 from ⟨hw.1 _,hw.2 _⟩)
  rw [Jet.affine_val,Jet.affine_val]
  exact abs_le.mpr ⟨by linarith only [p.2,q.1],by linarith only [q.2,p.1]⟩

variable {W : Sizes} {D : Zone} {v w : Point} (b : W.Holds D)
    (hv : v ∈ cube Pair) (hw : w ∈ cube Pair)

include b hv hw

theorem Holds.delta_c : |D.c.val w-D.c.val v| ≤ real W.c.b :=
  (delta (false,false) b.hc hv hw).trans b.c.2

theorem Holds.delta_t : |D.θ.val w-D.θ.val v| ≤ real W.θ.b :=
  (delta (false,true) b.ht hv hw).trans b.θ.2

theorem Holds.delta_a : |D.α.val w-D.α.val v| ≤ real W.α.b :=
  (delta (true,false) D.tile.vert.le hv hw).trans b.α.2

theorem Holds.delta_p : |D.φ.val w-D.φ.val v| ≤ real W.φ.b :=
  (delta (true,true) D.tile.horiz.le hv hw).trans b.φ.2

def travel (W : Sizes) := (times 100 ((point W.c.b).add (point W.θ.b))).quo 93

omit hv hw b in
theorem travel_ok (W : Sizes) :
    W.travel.Holds ((real W.c.b+real W.θ.b)*100/93) := by
  have u := (((point_ok W.c.b).add (point_ok W.θ.b)).times 100).quo (show (0:ℤ)<93 by decide)
  rw [Int.cast_ofNat,Int.cast_ofNat,mul_comm] at u
  exact u

end Sizes
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball

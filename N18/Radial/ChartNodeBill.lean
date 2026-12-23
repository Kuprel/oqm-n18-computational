import N18.Radial.ChartAnchor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


namespace Anchor

def value (A : Anchor) (a : Bool) (A₀ : Triple Library) (L : Interval) :=
  let W := A.t.flip a
  let X := A.X a
  let read (l : Library) := (l.val.lookup true L A.c W X).mix
  (((read A₀.base).add (A.z.mul (read A₀.lat))).add ((A.U a).mul (read A₀.axis)))

variable {A : Anchor} {D : Zone} {v : Point} (b : A.Holds D v)
    (h : D.Narrow) (hv : v ∈ cube Pair) (a : Bool)
    {e : ℚ} {L : Interval} (hd : L.Holds (e:ℝ)⁻¹)
include b h hv hd

theorem Holds.value (p q : Three) :
    (A.value a (Triple.catalog e p q) L).Holds ((D.combined a e p q).val v) := by
  rw [Zone.combined_val]
  have c (r s : Power.P) := (lookup_ok r s true hd b.c (b.t.flip a) (b.X a h hv)
    (D.X_mem a h.good hv)).1
  exact ((c _ _).add (b.z.mul (c _ _))).add ((b.U a h hv).mul (c _ _))

theorem Holds.signed (q : Ball.Data) (s k : Bool) :
    ((A.value a (Triple.catalog e (Three.ofData (source D.u) s) (Three.ofData q s)) L).flip k).Holds
      ((D.signed q e s k a).val v) :=
  (b.value h hv a hd _ _).flip k

end Anchor
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball

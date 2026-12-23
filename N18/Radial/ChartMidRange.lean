import N18.Radial.ChartMidRays

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real Mesh

namespace Rays

def bounds (U : Rays) (E : Edges) (s a : Bool) : Span :=
  let I := E.projected (U.axis a)
  Cosine.band (U.row a) s E.a E.b (firstRay U.key I) (rayCount U.key I)

def part (U : Rays) (E : Edges) (D : Branch) (a : Bool) : Span :=
  if D.take a then
    let I := U.bounds E D.straight a
    if D.positive then I else I.neg
  else Span.pt 0

def levels (U : Rays) (E : Edges) (D : Branch) :=
  (U.part E D true).add (U.part E D false)

variable {w : Site} {E : Edges} {P : Pane} {U : Rays} {R : Frame}
    (hw : w.Valid) (ht : w.Tables) (v : U.Valid w) (p : P.Good) (h : E.Matches P 13)
    (hr : R ∈ P.region)

include hw ht v p h hr

theorem bounds_ok (s a : Bool) :
    (U.bounds E s a).Holds (w.offer s a (latitude R) (longitude R)) := by
  have hp := Edges.projected_ok hw a p h (p.lat_mem hr)
    (show longitude R ∈ Icc P.c P.d from ⟨hr.2.1.le,hr.2.2⟩)
  rw [← v.1 a] at hp
  have d := rays_ok v.2.1 hp
  have e := abs_le.mp (Site.coord_bound hw a (latitude R) (longitude R))
  rw [← w.field_eq _ _ _ _ _ (cos_arccos e.1 e.2)]
  have ra := (circular_ok h.1 p.limits.1 (by norm_num)).2
  have rb := (circular_ok h.2.1 p.limits.2.1 (by norm_num)).2
  apply Cosine.enclose (ht a) (v.2.2 a) d.1 d.2.1 d.2.2
    (ra.mono (by norm_num)) (rb.mono (by norm_num)) (abs_sin_le_one _) (abs_sin_le_one _)
  rw [latitude_eq]
  exact ⟨hr.1.1.le,hr.1.2⟩

theorem part_ok (D : Branch) (a : Bool) :
    (U.part E D a).Holds (D.term w a (latitude R) (longitude R)) := by
  have e := bounds_ok hw ht v p h hr D.straight a
  unfold part Branch.term
  split
  · cases j : D.positive
    · simpa only [j,N18.sign,Bool.false_eq_true,if_false,neg_one_mul] using e.neg
    · simpa only [j,N18.sign,if_true,one_mul] using e
  · simpa using Span.point 0

theorem levels_ok (D : Branch) :
    (U.levels E D).Holds (D.level w (latitude R) (longitude R)) :=
  (part_ok hw ht v p h hr D true).add (part_ok hw ht v p h hr D false)

end Rays

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

import N18.Majority.Positive

/-! # Reducing arbitrary cuts to two invariant cuts -/
noncomputable section
namespace N18.Majority

def mirrorTest (f : Token → ℝ) (p : Token) := f (reflectLabel p)
def smaller (f : Token → ℝ) (p : Token) := min (f p) (mirrorTest f p)
def larger (f : Token → ℝ) (p : Token) := max (f p) (mirrorTest f p)

variable {f : Token → ℝ}

theorem even_small (f : Token → ℝ) : EvenLabel (smaller f) := by
  intro p
  simp only [smaller,mirrorTest,reflect_twice,min_comm]

theorem even_large (f : Token → ℝ) : EvenLabel (larger f) := by
  intro p
  simp only [larger,mirrorTest,reflect_twice,max_comm]

theorem sorted_total (f : Token → ℝ) : smaller f + larger f = f + mirrorTest f := by
  funext p
  exact min_add_max _ _

theorem Regular.mirror (h : Regular f) : Regular (mirrorTest f) := by
  refine ⟨fun p => h.range _,fun k x θ => ?_⟩
  simp only [mirrorTest,reflectLabel,invert,neg_add_rev,add_comm _ (-θ),← sub_eq_add_neg]
  exact (h.periodic _ _).sub_eq _

theorem Regular.small (h : Regular f) : Regular (smaller f) :=
  ⟨fun p => ⟨le_min (h.range p).1 (h.mirror.range p).1,
      (min_le_left ..).trans (h.range p).2⟩,fun k x θ =>
    congrArg₂ min (h.periodic k x θ) (h.mirror.periodic k x θ)⟩

theorem Regular.large (h : Regular f) : Regular (larger f) :=
  ⟨fun p => ⟨(h.range p).1.trans (le_max_left ..),
      max_le (h.range p).2 (h.mirror.range p).2⟩,fun k x θ =>
    congrArg₂ max (h.periodic k x θ) (h.mirror.periodic k x θ)⟩

theorem Regular.rectangle (h : Regular f) : Limited (rectangleTest f) :=
  (h.range.limited.pre Prod.fst).mul (h.range.limited.pre Prod.snd)

theorem sorted_products (a b c d : ℝ) :
    a*c+b*d ≤ min a b*min c d + max a b*max c d := by
  rcases le_total a b with u|u <;> rcases le_total c d with v|v
  · rw [min_eq_left u,min_eq_left v,max_eq_right u,max_eq_right v]
  · rw [min_eq_left u,min_eq_right v,max_eq_right u,max_eq_left v]
    linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  · rw [min_eq_right u,min_eq_left v,max_eq_left u,max_eq_right v]
    linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  · rw [min_eq_right u,min_eq_right v,max_eq_left u,max_eq_left v,add_comm]

variable {m n : ℕ} {a : Design m n} {c s t u : ℝ}

theorem Corridor.sort_bound (o : Corridor a c s) (h : Regular f) :
    2*o.jointLaw (rectangleTest f) ≤
      o.jointLaw (rectangleTest (smaller f)) + o.jointLaw (rectangleTest (larger f)) := by
  have e := o.positive _
    ((h.small.rectangle.add h.large.rectangle).sub (h.rectangle.add h.mirror.rectangle))
    (fun p => sub_nonneg.mpr (sorted_products (f p.1) (mirrorTest f p.1)
      (f p.2) (mirrorTest f p.2)))
  change 0 ≤ o.jointLaw ((rectangleTest (smaller f)+rectangleTest (larger f)) -
      (rectangleTest f + rectangleTest (mirrorTest f))) at e
  have r : o.jointLaw (rectangleTest (mirrorTest f)) = o.jointLaw (rectangleTest f) :=
    o.reflect (rectangleTest f)
  rw [map_sub,map_add,map_add,r,← two_mul] at e
  exact sub_nonneg.mp e

#print axioms Corridor.sort_bound
end N18.Majority

import N18.Radial.ChartTinyFocusSign

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

namespace Leg
variable (L : Leg) (T : Tilt)

/-- Unit-scale meridian after rotation, measured outward from the root. -/
def y (R : Frame) :=
  sign L.ring.pos * ((rect (T.starRotation L.choice) R).1 - L.ring.C.root)

def angle (R : Frame) := (rect (T.starRotation L.choice) R).2

def limit : ℚ := if L.ring.pos then 1-L.ring.C.root else L.ring.C.root

def strip (α β : ℝ) (ord : α ≤ β) : Strip :=
  ⟨T.starRotation L.choice,1,L.ring.C.root,sign L.ring.pos,α,β,zero_lt_one,
    by cases L.ring.pos <;> simp [sign],ord⟩

theorem strip_y (α β : ℝ) (ord : α ≤ β) :
    (L.strip T α β ord).y = L.y T := by
  funext R
  simp only [strip,Strip.y,y,one_mul]

theorem strip_mass {α β : ℝ} (ord : α ≤ β) {l u : ℝ} (hu : l ≤ u) :
    uniform.real {R | L.y T R ∈ Icc l u ∧ L.angle T R ∈ Icc α β} ≤ (β-α)*(u-l) := by
  have h := (L.strip T α β ord).mass hu
  rw [Strip.band,L.strip_y] at h
  simpa only [Strip.weight,Strip.angle,angle,strip,div_one] using h

variable {T} {x : Table}

theorem lead (hL : L ∈ all) (h : x ∈ L.live T) :
    L.ring.y T x.1.1 + T.offset L.ring.C x.1.1 L.ring.b =
      T.den L.choice * L.y T x.1.1 := by
  rw [← L.branch h.2.2.1,T.star_lead,L.direction h.2.2.1,y,T.star_rect,
    abs_of_pos (L.positive hL h)]

theorem available (hL : L ∈ all) (h : x ∈ L.live T) :
    L.ring.y T x.1.1 = T.den L.choice * L.y T x.1.1 -
      sign L.ring.b * L.ring.C.polarity * T.c *
        (Hats.height x.1.1 - sign L.e * T.t * L.ring.C.root) := by
  rw [← h.2.2.1,← L.lead hL h,Tilt.offset,Tilt.shift]
  ring

theorem y_mem (hL : L ∈ all) (h : x ∈ L.live T) :
    L.y T x.1.1 ∈ Ioc (0:ℝ) L.limit := by
  have hp : 0 < T.den L.choice * L.y T x.1.1 := (L.lead hL h) ▸ h.2.2.2
  refine ⟨pos_of_mul_pos_right hp (T.den_pos _).le,?_⟩
  have hi := (rect_range (T.starRotation L.choice) x.1.1).1
  rw [y,limit]
  cases L.ring.pos <;> norm_num [sign] <;> linarith only [hi.1,hi.2]

theorem folded (hL : L ∈ all) (h : x ∈ L.live T) :
    foldSign (T.starRotation L.choice) x.1.1 = sign L.e :=
  (T.star_fold_pos (L.positive hL h)).trans h.2.2.1

theorem coordinate (hL : L ∈ all) (h : x ∈ L.live T) :
    T.star x.1.1 L.choice = L.ring.C.root + sign L.ring.pos * L.y T x.1.1 := by
  rw [y,T.star_rect,abs_of_pos (L.positive hL h),← mul_assoc,← sq,sign_sq,one_mul]
  ring

end Leg

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

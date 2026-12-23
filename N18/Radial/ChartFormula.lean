import N18.Radial.ChartDensity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh Real Threshold Records

def initial (t : ℝ) : Profile :=
  if 99/100 ≤ t then makeProfile polar_transforms polar_fields
  else makeProfile low_transforms low_fields

def surface (T : Profile) (d c t : ℝ) (s b : Bool) (α φ : ℝ) :=
  density (initial t).shape T.shape s b d (c/d) c t α φ

def inner (c t : ℝ) := surface (makeProfile high_transforms high_fields) (3/50) c t

def outer (c t : ℝ) := surface (makeProfile outer_transforms outer_fields) (7/100) c t

variable {p t : ℝ} (hp : 1/2 ≤ p) (ht : t ∈ Icc (0:ℝ) 1)
    {R : Frame} (hR : Interior R)

theorem start_eq : start (tilt t ht) = initial t := by
  simp only [start,tilt,initial,abs_of_nonneg ht.1]

include hR in
theorem required_eq (hq : p ≤ 53/100) (s b : Bool) :
    Offers.required hp hq (tilt t ht) ((R,s),b) =
      inner (bias p) t s b (latitude R) (longitude R) := by
  have e := price hp (lt_of_le_of_lt hq (by norm_num : (53/100:ℝ)<1)) ht hR
    start finish (53/100) (interpolation p) s b
  rw [start_eq,show bias (53/100) = 3/50 by norm_num [bias]] at e
  exact e

include hR in
theorem needed_eq (hq : p ≤ 107/200) (s b : Bool) :
    Bridge.needed hp hq (tilt t ht) ((R,s),b) =
      outer (bias p) t s b (latitude R) (longitude R) := by
  have e := price hp (Bridge.strict hq) ht hR start Bridge.finish (107/200) (Bridge.t p) s b
  rw [start_eq,show bias (107/200) = 7/100 by norm_num [bias]] at e
  exact e

end Chart
end
end N18.Interpolation.LabelLaw.Ball

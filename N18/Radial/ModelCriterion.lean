import N18.Radial.CapPreparation
import N18.Radial.FieldsHigh
import N18.Radial.FieldsLow
import N18.Radial.FieldsPolar

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

open Records

/-- The two preparations at zero bias use the same offered-pair law.
The choice between them can depend on Alice's setting. -/
def start (u : Direction) : Profile :=
  if 99/100 ≤ |u.z| then makeProfile polar_transforms polar_fields
  else makeProfile low_transforms low_fields

def finish (_ : Direction) : Profile := makeProfile high_transforms high_fields

abbrev Table := (Frame × Bool) × Bool

def interpolation (p : ℝ) := (2*p-1)/(3/50)

theorem parameter (p : ℝ) :
    p = blend (interpolation p) (1/2) (53/100) := by
  unfold blend interpolation
  ring

theorem parameter_bounds {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100) :
    0 ≤ interpolation p ∧ interpolation p ≤ 1 := by
  unfold interpolation
  constructor <;> linarith

def tableLaw := both (both uniform)

theorem responses (v : Direction) : Measurable fun x => rule capAxis x v :=
  rule_meas cap_obs.simple_rule cap_obs.ring_rule v

variable {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1)

def preparationAt (u : Direction) (a : Bool) :=
  mixedPrep h h' (preparation start) (preparation finish)
    (1/2) (53/100) (interpolation p) u a

theorem prep_int (u : Direction) (a : Bool) :
    Integrable (preparationAt h h' u a) (both uniform) :=
  mixedPrep_int h h' (preparation start) (preparation finish) (1/2) (53/100)
    (interpolation p) u a

def demand (u : Direction) (x : Table) :=
  split (preparationAt h h' u true) x + split (preparationAt h h' u false) x

theorem selected_mass (hq : p ≤ 53/100) (u : Direction) (a : Bool) :
    (∫ x, split (preparationAt h h' u a) x ∂tableLaw) = prior p u a := by
  have i := parameter_bounds h hq
  rw [tableLaw,split_mass (prep_int h h' u a)]
  exact mixedPrep_mass h h' (preparation start) (preparation finish) (1/2) (53/100)
    (interpolation p) (parameter p) le_rfl (by norm_num)
    (by norm_num) (by norm_num) i.1 i.2 responses _ _

theorem normalized (hq : p ≤ 53/100) (u : Direction) :
    (∫ x, demand h h' u x ∂tableLaw) = 1 := by
  have hi (a : Bool) : Integrable (split (preparationAt h h' u a)) tableLaw :=
    split_integrable (prep_int h h' u a)
  unfold demand
  rw [integral_add (hi true) (hi false),selected_mass h h' hq,selected_mass h h' hq,prior_add]

theorem criterion (hq : p ≤ 53/100) {ν : Measure (Table × Table)}
    (J L : Table × Table → ℝ)
    (hj : Integrable J ν) (hl : Integrable L ν) (hj' : 0 ≤ᵐ[ν] J) (hl' : 0 ≤ᵐ[ν] L)
    (j1 : ∫ x, J x ∂ν = 1) (l1 : ∫ x, L x ∂ν = 1)
    (cuts : ∀ u, ∀ A : Set Table, MeasurableSet A →
       (∫ x in A ×ˢ A, blend (interpolation p) (J x) (L x) ∂ν) ≤
       ∫ x in A, demand h h' u x ∂tableLaw) :
    OneBit p := by
  have i := parameter_bounds h hq
  exact of_pure h h' (preparation start) (preparation finish) (1/2) (53/100) (interpolation p)
    J L (parameter p) le_rfl (by norm_num) (by norm_num) (by norm_num)
    i.1 i.2 hj hl hj' hl' j1 l1 responses cuts

end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.PatchMass

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Offers

abbrev Pair := ((Frame × Bool) × Bool) × ((Frame × Bool) × Bool)

def send (s b : Bool) (x : Frame × Frame) : Pair :=
  (((x.1,true),true),((x.2,s),b))

theorem send_meas (s b : Bool) : Measurable (send s b) := by
  unfold send
  fun_prop

def column (s b : Bool) := base.map (send s b)
def reference := column true true + column true false + column false true + column false false

namespace Patch
variable (p : Patch)

def event := {x : Pair | (x.2.1.2,x.2.2) = (p.straight,p.positive)}

theorem event_meas : MeasurableSet p.event :=
  (show Measurable (fun x : Pair => (x.2.1.2,x.2.2)) by fun_prop)
    (measurableSet_singleton (p.straight,p.positive))

def offer (k : Bool) : Pair → ℝ :=
  p.event.indicator (fun x => p.density k (x.1.1.1,x.2.1.1))

theorem offer_meas (k : Bool) : Measurable (p.offer k) :=
  ((p.meas k).comp (show Measurable (fun x : Pair => (x.1.1.1,x.2.1.1)) by fun_prop)).indicator
    p.event_meas

theorem nonneg (k : Bool) (hp : p.check = true) (x : Pair) : 0 ≤ p.offer k x := by
  unfold offer
  exact indicator_nonneg (fun a _ => (p.bounds k hp (a.1.1.1,a.2.1.1)).1) _

theorem offer_at (k s b : Bool) (x : Frame × Frame) :
    p.offer k (send s b x) =
      if (s,b) = (p.straight,p.positive) then p.density k x else 0 := by
  simp [offer,event,Set.indicator,send]

theorem column_int (k : Bool) (hp : p.check = true) (s b : Bool) :
    Integrable (p.offer k) (column s b) := by
  unfold column
  rw [integrable_map_measure (p.offer_meas k).aestronglyMeasurable (send_meas s b).aemeasurable]
  simp only [Function.comp_def,offer_at]
  by_cases h : (s,b) = (p.straight,p.positive)
  · simp only [if_pos h]
    exact p.integrable k hp
  · simp only [if_neg h]
    exact integrable_const _

theorem column_mass (k : Bool) (hp : p.check = true) (s b : Bool) :
    (∫ x, p.offer k x ∂column s b) =
      if (s,b) = (p.straight,p.positive) then (p.mass:ℝ) else 0 := by
  rw [column,integral_map (send_meas s b).aemeasurable (p.offer_meas k).aestronglyMeasurable]
  simp_rw [offer_at]
  by_cases h : (s,b) = (p.straight,p.positive)
  · simp only [if_pos h]
    exact p.mean k hp
  · simp only [if_neg h,integral_zero]

theorem offer_int (k : Bool) (hp : p.check = true) : Integrable (p.offer k) reference :=
  (((p.column_int k hp true true).add_measure (p.column_int k hp true false)).add_measure
    (p.column_int k hp false true)).add_measure (p.column_int k hp false false)

theorem offer_mass (k : Bool) (hp : p.check = true) :
    (∫ x, p.offer k x ∂reference) = (p.mass:ℝ) := by
  have a := p.column_int k hp true true
  have b := p.column_int k hp true false
  have c := p.column_int k hp false true
  have d := p.column_int k hp false false
  rw [reference,integral_add_measure ((a.add_measure b).add_measure c) d,
    integral_add_measure (a.add_measure b) c,integral_add_measure a b]
  simp_rw [column_mass p k hp]
  cases h : p.straight <;> cases e : p.positive <;> simp

end Patch
end Offers

end
end N18.Interpolation.LabelLaw.Ball

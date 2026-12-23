import N18.Radial.ResponseShape

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- The two response laws and their reversals are common to every
preparation. The signed densities may depend on Alice's input. -/
def rule (axis : X → Direction) (x : X × Bool) (v : Direction) : Bool :=
  if x.2 then bit (dot v (axis x.1)) else bit (roots (dot v (axis x.1)))

theorem rule_meas {axis : X → Direction}
    (hs : ∀ v : Direction, Measurable fun x => bit (dot v (axis x)))
    (hb : ∀ v : Direction, Measurable fun x => bit (roots (dot v (axis x)))) (v : Direction) :
    Measurable fun x => rule axis x v := by
  have h : MeasurableSet {x : X × Bool | x.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  exact Measurable.ite h ((hs v).comp measurable_fst) ((hb v).comp measurable_fst)

def fields (axis : X → Direction) (S : Direction → Shape)
    (u w : Direction) (x : X × Bool) :=
  if x.2 then 2*(S u).first w (axis x.1) else 2*(S u).second w (axis x.1)

omit [MeasurableSpace X] in
theorem fields_align (axis : X → Direction) (S : Direction → Shape)
    (u w : Direction) (x : X × Bool) :
    0 ≤ fields axis S u w x * sign (rule axis x w) := by
  rcases x with ⟨z,a⟩
  cases a
  · change 0 ≤ 2*(S u).second w (axis z)*sign (bit (roots (dot w (axis z))))
    rw [mul_assoc]
    exact mul_nonneg (by norm_num) ((S u).second_bound w (axis z))
  · change 0 ≤ 2*(S u).first w (axis z)*sign (bit (dot w (axis z)))
    rw [mul_assoc]
    exact mul_nonneg (by norm_num) ((mul_nonneg (S u).nonneg (abs_nonneg _)).trans
      ((S u).first_bound w (axis z)))

/-- The required spherical integral is linear in the signed fields.
Absolute values and the four positive label densities are handled by the
selection construction. -/
def channels (axis : X → Direction) (S : Direction → Shape)
    (hs : ∀ v : Direction, Measurable fun x => bit (dot v (axis x)))
    (hb : ∀ v : Direction, Measurable fun x => bit (roots (dot v (axis x))))
    (hi : ∀ u w, Integrable (fun x => (S u).first w (axis x)) μ)
    (hj : ∀ u w, Integrable (fun x => (S u).second w (axis x)) μ)
    (moment : ∀ u w v,
      (∫ x, (S u).first w (axis x)*sign (bit (dot v (axis x))) +
        (S u).second w (axis x)*sign (bit (roots (dot v (axis x)))) ∂μ) =
        dot w v/2) :
    Pure (both μ) (rule axis) := by
  have hint (u w : Direction) : Integrable (fields axis S u w) (both μ) :=
    integrable_both.mpr ⟨(hi u w).const_mul 2, (hj u w).const_mul 2⟩
  refine ⟨fields axis S, hint, fun u w => ae_of_all _ (fields_align axis S u w), ?_⟩
  intro u w v
  rw [integral_both (sign_integrable (hint u w) (rule_meas hs hb v))]
  simp only [fields,rule,if_true,Bool.false_eq_true,if_false, mul_assoc, ← mul_add]
  rw [integral_const_mul,moment]
  ring

end
end N18.Interpolation.LabelLaw

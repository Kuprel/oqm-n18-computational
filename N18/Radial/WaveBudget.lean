import N18.Radial.WavePrices

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

/-- A pair of northern knots contributes a polynomial of degree two in the moments. -/
def Patch.square (q : Patch) (k : Bool) (M : Moments) : ℝ :=
  ∑ i, M q.u i * (Phase.amplitude k q.a q.b q.c i * M q.v i)

def quadratic (k : Bool) (M : Moments) : List Patch → ℝ
  | [] => 0
  | q::ps =>
    (if (true,true) = (q.straight,q.positive) then q.square k M else 0) +
      quadratic k M ps

theorem Patch.value_int (q : Patch) (k : Bool) (M : Moments) (hq : q.check = true) :
    Integrable (q.value k M) uniform := by
  unfold value factor
  exact integrable_finsetSum _ fun i _ =>
    ((q.v.feature_int (q.checks hq).2.1 i).const_mul _).const_mul _

theorem Patch.value_eq (q : Patch) (k : Bool) (E : Set Frame) (hq : q.check = true) :
    (∫ S in E, q.value k (Node.coord E) S ∂uniform) = q.square k (Node.coord E) := by
  unfold value factor
  rw [integral_finsetSum _ (fun i _ =>
    (((q.v.feature_int (q.checks hq).2.1 i).const_mul
      (Phase.amplitude k q.a q.b q.c i)).const_mul (q.u.coord E i)).integrableOn)]
  simp only [integral_const_mul,square,Node.coord]

theorem quad_price (k : Bool) {ps : List Patch} (h : ps.all Patch.check = true)
    (E : Set Frame) :
    Integrable (fun S => price k (Node.coord E) ps (northTag S)) uniform ∧
    (∫ S in E, price k (Node.coord E) ps (northTag S) ∂uniform) =
      quadratic k (Node.coord E) ps := by
  induction ps with
  | nil => exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨ib,eb⟩ := ih h.2
    let v : Frame → ℝ := if (true,true) = (q.straight,q.positive) then
      q.value k (Node.coord E) else 0
    have iv : Integrable v uniform := by
      unfold v
      split
      · exact q.value_int k (Node.coord E) h.1
      · exact integrable_zero _ _ _
    have ev : (∫ S in E, v S ∂uniform) =
        if (true,true) = (q.straight,q.positive) then q.square k (Node.coord E) else 0 := by
      unfold v
      split
      · exact q.value_eq k E h.1
      · exact integral_zero _ _
    have he : (fun S => price k (Node.coord E) (q::ps) (northTag S)) =
        fun S => v S + price k (Node.coord E) ps (northTag S) := by
      funext S
      obtain ⟨a,b,s,t,x,y,z⟩ := q
      cases s <;> cases t <;> rfl
    rw [he,quadratic,integral_add iv.integrableOn ib.integrableOn,ev,eb]
    exact ⟨iv.add ib,rfl⟩

def selfPrice (p : ℝ) (M : Moments) :=
  blend (interpolation p) (quadratic true M lowPairs) (quadratic false M highPairs)

theorem self_eq (p : ℝ) (E : Set Frame) :
    (∫ S in E, charge p E (northTag S) ∂uniform) = selfPrice p (Node.coord E) := by
  obtain ⟨ia,ea⟩ := quad_price true (ps := lowPairs) ((Bool.and_eq_true _ _).mp low_check).1 E
  obtain ⟨ib,eb⟩ := quad_price false (ps := highPairs) ((Bool.and_eq_true _ _).mp high_check).1 E
  simp_rw [charge_eq,quoteAt,selfPrice,blend]
  rw [integral_add (ia.const_mul _).integrableOn (ib.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,ea,eb]

def rest (p : ℝ) (M : Moments) (d : Table → ℝ) (s b : Bool) :=
  ∫ S, max 0 (quoteAt p M (tag s b S) - d (tag s b S)) ∂uniform

def budget (p : ℝ) (M : Moments) (d : Table → ℝ) :=
  selfPrice p M + rest p M d false true +
    (rest p M d true false + rest p M d false false)

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)

def required (u : Direction) : Table → ℝ :=
  demand h (lt_of_le_of_lt hq (by norm_num : (53/100:ℝ) < 1)) u

theorem north_int {f : Table → ℝ} (hi : Integrable f tableLaw) :
    Integrable (fun S => f (northTag S)) uniform :=
  (integrable_both.mp (integrable_both.mp hi).1).1

theorem budget_eq (u : Direction) (E : Set Frame) :
    score E (excess h hq u E) =
    budget p (Node.coord E) (required h hq u) -
      ∫ R in E, required h hq u (northTag R) ∂uniform := by
  unfold score excess
  rw [integral_sub (north_int (charge_int h hq E)).integrableOn
    (north_int (demand_integrable h hq u)).integrableOn,self_eq]
  simp only [budget,rest,required,charge_eq]
  ring

def Budgets : Prop :=
  ∀ u, ∀ E : Set Frame, MeasurableSet E →
    budget p (Node.coord E) (required h hq u) ≤
      ∫ R in E, required h hq u (northTag R) ∂uniform

theorem budgets_iff : Cuts h hq ↔ Budgets h hq := by
  rw [north_iff]
  unfold NorthCuts Budgets
  simp_rw [budget_eq,sub_nonpos]

theorem projective_of_budgets (hc : Budgets h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((budgets_iff h hq).mpr hc)

end Offers

end
end N18.Interpolation.LabelLaw.Ball

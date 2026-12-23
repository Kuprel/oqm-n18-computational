import N18.Radial.WaveMoments

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

abbrev Moments := Node → Fin 7 → ℝ

def price (k : Bool) (M : Moments) : List Patch → Table → ℝ
  | [],_ => 0
  | q::ps,x =>
    (if (x.1.2,x.2) = (q.straight,q.positive) then q.value k M x.1.1 else 0) +
      price k M ps x

theorem single_price (k : Bool) (q : Patch) (h : q.check = true) (x : Table) (E : Set Frame) :
    Integrable (fun R => q.offer k (northTag R,x)) uniform ∧
    (∫ R in E, q.offer k (northTag R,x) ∂uniform) =
    if (x.1.2,x.2) = (q.straight,q.positive) then q.value k (Node.coord E) x.1.1 else 0 := by
  obtain ⟨⟨S,s⟩,b⟩ := x
  change Integrable (fun R => q.offer k (send s b (R,S))) uniform ∧
    (∫ R in E, q.offer k (send s b (R,S)) ∂uniform) =
      if (s,b) = (q.straight,q.positive) then q.value k (Node.coord E) S else 0
  simp_rw [Patch.offer_at]
  by_cases he : (s,b) = (q.straight,q.positive)
  · simp only [if_pos he]
    exact ⟨q.line_int k h S,q.line_eq k h E S⟩
  · simp only [if_neg he,integral_zero]
    exact ⟨integrable_zero _ _ _,trivial⟩

theorem sum_price (k : Bool) {ps : List Patch} (h : ps.all Patch.check = true)
    (x : Table) (E : Set Frame) :
    Integrable (fun R => density k ps (northTag R,x)) uniform ∧
    (∫ R in E, density k ps (northTag R,x) ∂uniform) = price k (Node.coord E) ps x := by
  induction ps with
  | nil =>
    simp only [density,price,integral_zero]
    exact ⟨integrable_zero _ _ _,trivial⟩
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨ia,ea⟩ := single_price k q h.1 x E
    obtain ⟨ib,eb⟩ := ih h.2
    refine ⟨ia.add ib,?_⟩
    simp only [density,price]
    rw [integral_add ia.integrableOn ib.integrableOn,ea,eb]

def quoteAt (p : ℝ) (M : Moments) (x : Table) :=
  blend (interpolation p) (price true M lowPairs x) (price false M highPairs x)

theorem charge_eq (p : ℝ) (E : Set Frame) (x : Table) :
    charge p E x = quoteAt p (Node.coord E) x := by
  have l := (Bool.and_eq_true _ _).mp low_check
  have r := (Bool.and_eq_true _ _).mp high_check
  obtain ⟨ia,ea⟩ := sum_price true (ps := lowPairs) l.1 x E
  obtain ⟨ib,eb⟩ := sum_price false (ps := highPairs) r.1 x E
  unfold charge quoteAt plan left right blend
  rw [integral_add (ia.const_mul _).integrableOn (ib.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,ea,eb]

end Offers

end
end N18.Interpolation.LabelLaw.Ball

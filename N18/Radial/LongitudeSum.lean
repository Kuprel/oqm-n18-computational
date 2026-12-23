import N18.Radial.LongitudePrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers
open Phase

namespace Patch

def product (q : Patch) (k : Bool) (X : Coords) :=
  ∑ i, X q.u i * (∑ j, cell k q.a q.b q.c i j * X q.v j)

variable (q : Patch) (k : Bool)

theorem multiply_int (hq : q.check = true) (i : Slot) :
    Integrable (q.multiply k i) uniform := by
  unfold multiply
  exact integrable_finsetSum _ fun j _ =>
    (Node.component_int (q.checks hq).2.1 j).const_mul _

theorem multiply_eq (hq : q.check = true) (i : Slot) (E : Set Frame) :
    (∫ S in E, q.multiply k i S ∂uniform) =
    ∑ j, cell k q.a q.b q.c i j * coordinates E q.v j := by
  unfold multiply
  rw [integral_finsetSum _ fun j _ =>
    ((Node.component_int (q.checks hq).2.1 j).const_mul (cell k q.a q.b q.c i j)).integrableOn]
  simp only [integral_const_mul,coordinates]

theorem product_eq (hq : q.check = true) {E : Set Frame}
    (hm : MeasurableSet E) (he : Threshold.flip ⁻¹' E = E) :
    q.square k (Node.coord E) = q.product k (coordinates E) := by
  rw [← value_eq q k E hq]
  simp_rw [evaluate_eq q k hq _ hm he]
  unfold evaluate
  rw [integral_finsetSum _ fun i _ =>
    ((q.multiply_int k hq i).const_mul (coordinates E q.u i)).integrableOn]
  simp only [integral_const_mul,multiply_eq q k hq,product]

end Patch

def localPrice (k : Bool) (X : Coords) : List Patch → Table → ℝ
  | [],_ => 0
  | q::ps,x =>
    (if (x.1.2,x.2) = (q.straight,q.positive) then q.evaluate k X x.1.1 else 0) +
      localPrice k X ps x

def localTotal (k : Bool) (X : Coords) : List Patch → ℝ
  | [] => 0
  | q::ps =>
    (if (true,true) = (q.straight,q.positive) then q.product k X else 0) +
      localTotal k X ps

variable {E : Set Frame} (hm : MeasurableSet E) (he : Threshold.flip ⁻¹' E = E)

include hm he

theorem localPrice_eq {ps : List Patch} (hp : ps.all Patch.check = true) (k : Bool) (x : Table) :
    price k (Node.coord E) ps x = localPrice k (coordinates E) ps x := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    rw [price,localPrice,ih hp.2,q.evaluate_eq k hp.1 _ hm he]

theorem localTotal_eq {ps : List Patch} (hp : ps.all Patch.check = true) (k : Bool) :
    quadratic k (Node.coord E) ps = localTotal k (coordinates E) ps := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    rw [quadratic,localTotal,ih hp.2,q.product_eq k hp.1 hm he]

end Offers
end
end N18.Interpolation.LabelLaw.Ball

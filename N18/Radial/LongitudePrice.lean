import N18.Radial.LongitudeRegion
import N18.Radial.LongitudeNode

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers
open Phase

abbrev Coords := Node → Slot → ℝ

def coordinates (E : Set Frame) (q : Node) (i : Slot) : ℝ :=
  ∫ R in E, q.component i R ∂uniform

theorem coords_nn (E : Set Frame) {q : Node} (hq : q.valid = true) (i : Slot) :
    0 ≤ coordinates E q i := integral_nonneg (Node.component_nn hq i)

theorem coords_total (E : Set Frame) {q : Node} (hq : q.valid = true) :
    (∑ i, coordinates E q i) = ∫ R in E, q.weight (zed R) ∂uniform := by
  unfold coordinates
  rw [← integral_finsetSum _ fun i _ => (Node.component_int hq i).integrableOn]
  simp only [Node.component_sum]

namespace Patch

variable (q : Patch) (k : Bool)

def multiply (i : Slot) (S : Frame) :=
  ∑ j, cell k q.a q.b q.c i j * q.v.component j S

def evaluate (X : Coords) (S : Frame) :=
  ∑ i, X q.u i * q.multiply k i S

theorem multiply_nn (hq : q.check = true) (i : Slot) (S : Frame) :
    0 ≤ q.multiply k i S := by
  obtain ⟨_,hv,ha,hb,hc⟩ := q.checks hq
  exact Finset.sum_nonneg fun j _ => mul_nonneg (cell_nn k ha hb hc i j) (Node.component_nn hv j S)

theorem folded_density (R S : Frame) :
    (q.density k (R,S)+q.density k (Threshold.flip R,S))/2 =
    ∑ i, q.u.component i R * q.multiply k i S := by
  simp only [density,Threshold.flip,Threshold.mirror_axial.fixed]
  rw [← add_mul,← mul_add]
  have aux (a b c : ℝ) : a*b*c/2 = a*(b/2)*c := by ring
  rw [aux,folded]
  simp only [tensor,multiply,Node.component,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem evaluate_eq (hq : q.check = true) (S : Frame) {E : Set Frame}
    (hm : MeasurableSet E) (he : Threshold.flip ⁻¹' E = E) :
    q.value k (Node.coord E) S = q.evaluate k (coordinates E) S := by
  have hm' : Measurable (fun R => q.density k (R,S)) :=
    (q.meas k).comp (measurable_id.prodMk measurable_const)
  rw [← line_eq q k hq E S,← Threshold.flip_avg hm' (q.line_int k hq S) hm he]
  simp_rw [folded_density]
  rw [integral_finsetSum _ (fun i _ =>
    ((Node.component_int (q.checks hq).1 i).mul_const (q.multiply k i S)).integrableOn)]
  simp only [integral_mul_const,evaluate,coordinates]

end Patch
end Offers
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.FixedOffers

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Offers

def tag (s b : Bool) (R : Frame) : Table := ((R,s),b)
def northTag := tag true true

theorem tag_meas (s b : Bool) : Measurable (tag s b) := by unfold tag; fun_prop

instance table_finite : IsFiniteMeasure tableLaw := by
  unfold tableLaw both
  infer_instance

theorem table_eq : tableLaw =
    uniform.map (tag true true) + uniform.map (tag false true) +
    (uniform.map (tag true false) + uniform.map (tag false false)) := by
  let a (s : Bool) := fun R : Frame => (R,s)
  let b (t : Bool) := fun x : Frame × Bool => (x,t)
  have ha (s) : Measurable (a s) := by unfold a;fun_prop
  have hb (t) : Measurable (b t) := by unfold b;fun_prop
  unfold tableLaw both
  rw [Measure.map_add _ _ (hb true),Measure.map_add _ _ (hb false),
    Measure.map_map (hb true) (ha true),Measure.map_map (hb true) (ha false),
    Measure.map_map (hb false) (ha true),Measure.map_map (hb false) (ha false)]
  rfl

theorem reference_prod : reference = (uniform.map northTag).prod tableLaw := by
  have e (s b) : column s b = (uniform.map northTag).prod (uniform.map (tag s b)) := by
    unfold northTag
    rw [Measure.map_prod_map uniform uniform (tag_meas true true) (tag_meas s b)]
    rfl
  rw [reference,table_eq,e,e,e,e,Measure.prod_add,Measure.prod_add,Measure.prod_add]
  ac_rfl

def toPair (x : Frame × Table) : Pair := (northTag x.1,x.2)

theorem toPair_meas : Measurable toPair :=
  ((tag_meas true true).comp measurable_fst).prodMk measurable_snd

theorem reference_eq : reference = (uniform.prod tableLaw).map toPair := by
  have e := Measure.map_prod_map uniform tableLaw (tag_meas true true)
    (measurable_id : Measurable (id : Table → Table))
  rw [Measure.map_id] at e
  exact reference_prod.trans e

def charge (p : ℝ) (E : Set Frame) (x : Table) :=
  ∫ R in E, plan p (northTag R,x) ∂uniform

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)
include h hq

theorem joint_int :
    Integrable (fun y => plan p (toPair y)) (uniform.prod tableLaw) := by
  have hi := (plan_law h hq).1
  rw [reference_eq] at hi
  exact hi.comp_measurable toPair_meas

theorem charge_int (E : Set Frame) : Integrable (charge p E) tableLaw := by
  have hi := (joint_int h hq).integrableOn (s := E ×ˢ (univ : Set Table))
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hi
  exact hi.integral_prod_right

theorem trapped_eq {A : Set Table} (hA : MeasurableSet A) :
    (∫ x in A ×ˢ A, plan p x ∂reference) =
    ∫ x in A, charge p (northTag ⁻¹' A) x ∂tableLaw := by
  have hi := (plan_law h hq).1
  rw [reference_eq] at hi
  have hf := (joint_int h hq).integrableOn (s := (northTag ⁻¹' A) ×ˢ A)
  rw [IntegrableOn,← Measure.prod_restrict] at hf
  rw [reference_eq,setIntegral_map (hA.prod hA) hi.aestronglyMeasurable
    toPair_meas.aemeasurable]
  change (∫ y in (northTag ⁻¹' A) ×ˢ A, plan p (toPair y) ∂uniform.prod tableLaw) = _
  rw [← Measure.prod_restrict,integral_prod_symm _ hf]
  rfl

end Offers

end
end N18.Interpolation.LabelLaw.Ball

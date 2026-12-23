import N18.Radial.ThresholdEdges

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

structure Positive (f : Pair → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  bdd : ∃ c, ∀ x, f x ≤ c

namespace Positive
variable {f g : Pair → ℝ}

theorem zero : Positive (fun _ => 0) := ⟨measurable_const,fun _ => le_rfl,0,fun _ => le_rfl⟩

theorem add (hf : Positive f) (hg : Positive g) : Positive (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf.bdd
  obtain ⟨b,hb⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas,fun x => add_nonneg (hf.nn x) (hg.nn x),
    a+b,fun x => add_le_add (ha x) (hb x)⟩

theorem scale (hf : Positive f) {a : ℝ} (ha : 0 ≤ a) : Positive (fun x => a*f x) := by
  obtain ⟨b,hb⟩ := hf.bdd
  exact ⟨measurable_const.mul hf.meas,fun x => mul_nonneg ha (hf.nn x),
    a*b,fun x => mul_le_mul_of_nonneg_left (hb x) ha⟩

theorem mix (hf : Positive f) (hg : Positive g) {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1) :
    Positive (fun x => blend t (f x) (g x)) :=
  (hf.scale (sub_nonneg.mpr ht)).add (hg.scale h)

theorem patch (k : Bool) {q : Patch} (h : q.check = true) : Positive (q.offer k) := by
  refine ⟨q.offer_meas k,q.nonneg k h,2*q.a+2*q.b+5/2*q.c,?_⟩
  intro x
  have ⟨a,b⟩ := q.bounds k h (x.1.1.1,x.2.1.1)
  unfold Patch.offer
  by_cases hx : x ∈ q.event
  · rw [indicator_of_mem hx]
    exact b
  · rw [indicator_of_notMem hx]
    exact a.trans b

theorem patches (k : Bool) {ps : List Patch} (h : check ps = true) :
    Positive (density k ps) := by
  have hh := ((Bool.and_eq_true _ _).mp h).1
  clear h
  induction ps with
  | nil => exact zero
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hh
    exact (patch k hh.1).add (ih hh.2)

theorem line (hf : Positive f) {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {u : Y → Pair} (hu : Measurable u) :
    Integrable (fun x => f (u x)) μ := by
  obtain ⟨b,hb⟩ := hf.bdd
  refine Integrable.of_bound (hf.meas.comp hu).aestronglyMeasurable b ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf.nn (u x))]
    apply hb

theorem kernel (hf : Positive f) : Kernel tableLaw f :=
  ⟨hf.nn,hf.meas,hf.line measurable_id,fun _ => hf.line (measurable_const.prodMk measurable_id),
    fun _ => hf.line (measurable_id.prodMk measurable_const)⟩

end Positive

def masked (f : Pair → ℝ) := {x : Pair | x.1 ∈ isNorth}.indicator f

theorem masked_pos {f : Pair → ℝ} (hf : Positive f) : Positive (masked f) := by
  obtain ⟨b,hb⟩ := hf.bdd
  refine ⟨hf.meas.indicator (measurable_fst north_meas),
    indicator_nonneg (fun x _ => hf.nn x),b,?_⟩
  intro x
  unfold masked
  by_cases h : x.1 ∈ isNorth
  · rw [indicator_of_mem (show x ∈ {y : Pair | y.1 ∈ isNorth} from h)]
    exact hb x
  · rw [indicator_of_notMem (show x ∉ {y : Pair | y.1 ∈ isNorth} from h)]
    exact (hf.nn x).trans (hb x)

end Threshold

end
end N18.Interpolation.LabelLaw.Ball

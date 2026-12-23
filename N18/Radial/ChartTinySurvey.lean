import N18.Radial.ChartTinyEdge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Phase Schur Mesh N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

namespace Edge
variable (e : Edge)
def mass (i : KeyId) := e.cap i * e.width

def drop (p : Vector) :=
  let l := dot e.v p
  let u := dot e.w p
  decide (l ≤ e.low ∧ u ≤ e.high ∧ (l < e.low ∨ u < e.high))

namespace Good
variable {e} {d : Table → ℝ} (h : e.Good d)
include h

theorem major (i : Axis) :
    Major e.region (mark i) (mean i.2 * (e.mass i.1:ℝ)) := by
  have hl : (e.l:ℝ) ≤ e.u := by exact_mod_cast h.width.le
  have hn : (0:ℝ) ≤ (e.cap i.1:ℝ) := by exact_mod_cast h.cap i.1
  apply Major.widen (u := mean i.2 * ((e.cap i.1:ℝ)*gain 1 0 (e.u-e.l))/2)
  · refine Major.zonal e.s e.b i.2 hl hn le_rfl ?_
    rintro x ⟨R,rfl,_,hr⟩
    obtain ⟨t,ht,he⟩ := interpolate hr
    exact ⟨R,⟨hr.1.le,hr.2.le⟩,rfl,by simpa using h.mark_le R ht he i⟩
  simp [mass,Edge.width,gain]
  apply le_of_eq
  ring

theorem cut (p : Vector) {x : Table} (hx : x ∈ e.region)
    (hd : d x ≤ bill mark (flat p) x) : (!e.drop p) = true := by
  obtain ⟨R,rfl,hR,hr⟩ := hx
  obtain ⟨t,ht,he⟩ := interpolate hr
  rw [h.bill_eq R ht he] at hd
  suffices v : e.drop p = false by simp [v]
  apply Bool.eq_false_iff.mpr
  intro y
  obtain ⟨a,b,c⟩ := of_decide_eq_true y
  exact (line_lt ht (by exact_mod_cast a : (dot e.v p:ℝ) ≤ e.low)
    (by exact_mod_cast b : (dot e.w p:ℝ) ≤ e.high) (by exact_mod_cast c)).not_ge
      ((h.cost R hR t ht he).trans hd)

end Good
end Edge

def family (es : List Edge) := {x | ∃ e ∈ es, x ∈ e.region}

def massesCap (es : List Edge) : Vector := cache fun i =>
  (es.map (fun e => e.mass i)).sum

def prune (es : List Edge) (p : Vector) := es.filter fun e => !e.drop p

structure Covers (A : Set Table) (d : Table → ℝ) (es : List Edge) : Prop where
  good : ∀ e ∈ es, e.Good d
  covers : ∀ᵐ x ∂tableLaw.restrict A, x ∈ family es

namespace Covers
variable {A : Set Table} {d : Table → ℝ} {es : List Edge} (h : Covers A d es)
include h

theorem cap (i : Axis) : masses A i ≤ spread (massesCap es) i := by
  have g := Major.list (S := Edge.region) (A := family es)
    (c := fun e => mean i.2 * (e.mass i.1:ℝ)) es (fun e he => (h.good e he).major i)
    (fun _ h => h)
  refine (g.integral (mark_int i).integrableOn h.covers).trans_eq ?_
  rw [spread,massesCap,cache_eq]
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def]
  clear h g
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact congrArg (_ + ·) ih

theorem next {K : Rates} (ha : Obstruction K d A) {p : Vector}
    (hp : ∀ i, quote K (masses A) i ≤ flat p i) : Covers A d (prune es p) := by
  refine ⟨fun e he => h.good e (List.mem_filter.mp he).1,?_⟩
  filter_upwards [h.covers,ae_restrict_mem ha.meas] with x hx ha'
  obtain ⟨e,he,hx⟩ := hx
  have ht : d x ≤ bill mark (flat p) x :=
    (ha.active x ha').trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hp i) (mark_nn _ _))
  exact ⟨e,List.mem_filter.mpr ⟨he,(h.good e he).cut p hx ht⟩,hx⟩

end Covers
end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartKeys

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open Phase N18.Interpolation.LabelLaw.Ball.Offers Finset

abbrev Rates := Axis → Axis → ℝ

def applyRates (U : Rates) (X Y : Axis → ℝ) :=
  ∑ i, X i * ∑ j, U i j * Y j

def single (b : Bool) (q : Patch) (i j : Axis) :=
  if i.1 = index (left q) ∧ j.1 = index (right q) then cell b q.a q.b q.c i.2 j.2 else 0

theorem single_eq (b : Bool) {q : Patch} (h : matchPair q = true) (X Y : Slices) :
    applyRates (single b q) (components X) (components Y) = q.joined b (X true true) Y := by
  unfold applyRates
  have expand (v : Axis → ℝ) : (∑ i, v i) = ∑ i : Fin 22, ∑ j : Slot, v (i,j) :=
    Fintype.sum_prod_type _
  simp only [expand]
  rw [sum_eq_single (index (left q))]
  · unfold Patch.joined
    refine sum_congr rfl fun i _ => ?_
    rw [read_left h,sum_eq_single (index (right q))]
    · simp only [single,read_right h,and_self,if_true]
    · intro j _ hj
      simp [single,hj]
    · simp
  · intro i _ hi
    simp [single,hi]
  · simp

def rates (b : Bool) : List Patch → Rates
  | [] => 0
  | p::ps => single b p + rates b ps

theorem add_eq (U V : Rates) (X Y : Axis → ℝ) :
    applyRates (U+V) X Y = applyRates U X Y + applyRates V X Y := by
  simp only [applyRates,Pi.add_apply,add_mul,sum_add_distrib,mul_add]

theorem rates_eq (b : Bool) {ps : List Patch} (h : ps.all matchPair = true) (X Y : Slices) :
    applyRates (rates b ps) (components X) (components Y) = jointSum b (X true true) Y ps := by
  induction ps with
  | nil => simp [applyRates,rates,jointSum]
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [rates,jointSum,add_eq,single_eq b h.1,ih h.2]

theorem rates_nn (b : Bool) {ps : List Patch} (hp : ps.all Patch.check = true) (i j : Axis) :
    0 ≤ rates b ps i j := by
  induction ps with
  | nil => exact le_rfl
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨_,_,ha,hb,hc⟩ := q.checks hp.1
    rw [rates]
    refine add_nonneg ?_ (ih hp.2)
    unfold single
    split
    · exact cell_nn b ha hb hc _ _
    · exact le_rfl

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball

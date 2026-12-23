import N18.Radial.ChartTinyRating
import N18.Radial.ChartLimits

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Fixed Bank N18.Interpolation.LabelLaw.Ball.Offers


/-- Every nonzero patch has its first vertex strictly above the
equator in the northern bank. This exact sparsity is needed before
dividing a mixed cost by height. -/
def sourceTest (p : Patch) :=
  decide ((0 < (index (left p)).val ∧ (index (left p)).val < 9) ∨
    (p.a = 0 ∧ p.b = 0 ∧ p.c = 0))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem source_base : lowPairs.all sourceTest = true := by decide +kernel
theorem source_high : highPairs.all sourceTest = true := by decide +kernel
theorem source_outer : outerPairs.all sourceTest = true := by decide +kernel

def live (i : Axis) := decide (0 < i.1.val ∧ i.1.val < 9)

variable {ps : List Patch} {r : ℝ} {i j : Axis}

theorem inactive (h : ps.all sourceTest = true) (e : live i = false) (k : Bool) (j : Axis) :
    rates k ps i j = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [rates,Pi.add_apply,Pi.add_apply,ih h.2,add_zero,single]
    split
    · next g =>
      rcases of_decide_eq_true h.1 with y|⟨ha,hb,hc⟩
      · have z : live i = true := by rw [live,g.1]; exact decide_eq_true y
        exact (Bool.noConfusion (e.symm.trans z))
      simp [ha,hb,hc,Phase.cell]
    rfl

theorem inactive_both (h : ps.all sourceTest = true)
    (a : live i = false) (b : live j = false) (r : ℝ) :
    Bank.both r ps i j = 0 := by
  simp only [Bank.both,Bank.rule,blend,inactive source_base a,inactive h a,
    inactive source_base b,inactive h b,mul_zero,add_zero]

/-- Retain the smaller of the two symmetric bounds at entries on
the support. All other entries vanish exactly. -/
def sparse (A : ArrayK) : ArrayK :=
  fun i j => if live i || live j then min (A i j) (A j i) else 0

theorem sparse_symm (A : ArrayK) (i j : Axis) :
    charges (sparse A) i j = charges (sparse A) j i := by
  rw [charges,charges,sparse,sparse,Bool.or_comm (live i),min_comm (A i j)]

theorem sparse_zero (A : ArrayK) (a : live i = false) (b : live j = false) :
    charges (sparse A) i j = 0 := by
  simp [charges,sparse,a,b,real_zero]

theorem partner_dead (a : partner i) : live i = false := by
  simp [live,not_lt.mpr (show 9 ≤ i.1.val from a)]

theorem sparse_pair (A : ArrayK) (i j : Axis) (a : partner i) (b : partner j) :
    charges (sparse A) i j = 0 :=
  sparse_zero A (partner_dead a) (partner_dead b)

theorem sparse_base (A : ArrayK) (a : i.1.val = 0) (b : partner j) :
    charges (sparse A) i j = 0 :=
  sparse_zero A (by simp [live,a]) (partner_dead b)

theorem sparse_ok {A : ArrayK} (h : Pay.Matrix A r ps) (s : ps.all sourceTest = true) :
    Pay.Matrix (sparse A) r ps := by
  refine ⟨h.valid,?_,?_⟩
  · intro i j
    unfold sparse
    split
    · exact le_min (h.pos i j) (h.pos j i)
    exact le_rfl
  intro i j
  rw [charges,sparse]
  split
  · rw [real_min]
    exact le_min (h.covers i j) ((show Bank.both r ps i j = Bank.both r ps j i from
      add_comm _ _).trans_le (h.covers j i))
  next e =>
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at e
    rw [inactive_both s e.1 e.2,real_zero]

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

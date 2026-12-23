import N18.Majority.MomentScore
import N18.Majority.OfferedFrame

/-! # The exact output law and sufficiency of the checked inequalities -/
noncomputable section
namespace N18.Majority

theorem hit_formula (x : ℝ) (j β : Bool) :
    x * hit j β = 1/2 * (x + sign β * (sign j * x)) := by
  cases j <;> cases β <;> simp [hit,sign] <;> ring

theorem opposite_hit_formula (x : ℝ) (j β : Bool) :
    x * hit (!j) β = 1/2 * (x - sign β * (sign j * x)) := by
  cases j <;> cases β <;> simp [hit,sign] <;> ring

theorem moment (A B : BeamForm) (β : Bool) (h : B.length = 1) :
    marginals A B β = (A.length + sign β * A.inner B)/4 := by
  have north (z θ : ℝ) :
      max (A.val z θ) 0 * hit (beamAnswer B z θ) β =
      1/2 * (max (A.val z θ) 0 + sign β * A.northScore B z θ) := hit_formula ..
  have south (z θ : ℝ) :
      max (-A.val z θ) 0 * hit (!(beamAnswer B z θ)) β =
      1/2 * (max (-A.val z θ) 0 - sign β * A.southScore B z θ) := opposite_hit_formula ..
  simp only [marginals,north,south,wholeNorth_mul,wholeSouth_mul,wholeNorth_add,wholeSouth_sub]
  have k := A.signed_mean B h
  unfold BeamForm.score at k
  linear_combination A.unsigned_mean / 2 + (sign β / 2)*k

theorem Sector.oneBit {p : ℝ} (h : Sector (bias p) (scale p)) (hp : 1/2 < p)
    (hq : p < 1) : OneBit p := h.of_moments hp hq moment

theorem Spans.oneBit {l r : ℕ} (h : Spans l r) {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : Harmonic.prob l ≤ bias p) (hr : bias p ≤ Harmonic.prob r) : OneBit p :=
  (h _ _ hl hr (by unfold scale; positivity) (by rw [scale_sq hp hq]; ring)).oneBit hp hq

#print axioms moment
#print axioms Spans.oneBit
end N18.Majority

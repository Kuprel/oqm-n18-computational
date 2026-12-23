import N18.Majority.TwoMeans

/-!
# The supporting inequality for the signed moment

Use a separate perturbation on each copy, by the nonnegative part of the
amplitude there. Only the continuous absolute values need to have equal
means on the two copies. No statement about the measure of ties is needed.
-/
noncomputable section
namespace N18.Majority
namespace BeamForm
variable (A B : BeamForm)

def northScore : Test := fun z θ => sign (beamAnswer B z θ)*max (A.val z θ) 0
def southScore : Test := fun z θ => sign (beamAnswer B z θ)*max (-A.val z θ) 0
def score := wholeNorth (A.northScore B) - wholeSouth (A.southScore B)
def raised (r : ℝ) : Test := fun z θ => |B.val z θ + r*max (A.val z θ) 0|
def translated (r : ℝ) : BeamForm := ⟨B.x+r*A.x,B.y+r*A.y,B.z+r*A.z⟩

theorem hits (z θ : ℝ) :
    sign (beamAnswer B z θ) * B.val z θ = |B.val z θ| := by
  by_cases h : 0 ≤ B.val z θ
  · simp [sign,beamAnswer,h,abs_of_nonneg h]
  · simp [sign,beamAnswer,h,abs_of_nonpos (le_of_not_ge h)]

theorem le_abs_sign (j : Bool) (x : ℝ) : sign j * x ≤ |x| := by
  cases j
  · simpa [sign] using neg_le_abs x
  · simpa [sign] using le_abs_self x

theorem upper_north (r : ℝ) :
    wholeNorth (fun z θ => |B.val z θ|) + r*wholeNorth (A.northScore B)
      ≤ wholeNorth (A.raised B r) := by
  rw [← wholeNorth_mul,← wholeNorth_add]
  refine wholeNorth_mono (B.bdd.abs.add (((beam_sign_bdd B).mul A.bdd.clip).scale r))
    (B.bdd.add (A.bdd.clip.scale r)).abs ?_
  intro z θ
  unfold northScore raised
  rw [← B.hits z θ,mul_left_comm r,← mul_add]
  exact le_abs_sign _ _

theorem upper_south (r : ℝ) :
    wholeNorth (fun z θ => |B.val z θ|) - r*wholeSouth (A.southScore B)
      ≤ wholeNorth (A.bent B r) := by
  have h : wholeSouth (fun z θ => |B.val z θ|) = wholeNorth (fun z θ => |B.val z θ|) :=
    equal_halves (Spherical.mean_continuous B.x B.y B.z).continuousOn
  have k : wholeSouth (A.bent B r) = wholeNorth (A.bent B r) :=
    equal_halves (A.bent_continuous B r).continuousOn
  rw [← h,← k,← wholeSouth_mul,← wholeSouth_sub]
  refine wholeSouth_mono (B.bdd.abs.sub (((beam_sign_bdd B).mul A.bdd.neg.clip).scale r))
    (B.bdd.sub (A.bdd.neg.clip.scale r)).abs ?_
  intro z θ
  unfold southScore bent
  rw [← B.hits z θ,mul_left_comm r,← mul_sub]
  exact le_abs_sign _ _

theorem translate_val (r z θ : ℝ) :
    (A.translated B r).val z θ = B.val z θ + r*A.val z θ := by
  simp only [translated,val]
  ring

theorem raised_bent (r z θ : ℝ) :
    A.raised B r z θ + A.bent B r z θ =
      |(A.translated B r).val z θ| + |B.val z θ| := by
  rw [raised,bent,translate_val]
  rcases le_total 0 (A.val z θ) with e|e
  · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),mul_zero,sub_zero]
  · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e),mul_zero,add_zero,
      mul_neg,sub_neg_eq_add,add_comm]

theorem tangent (r : ℝ) :
    r * A.score B ≤ (A.translated B r).length/2 - B.length/2 := by
  have k := add_le_add (A.upper_north B r) (A.upper_south B r)
  rw [← wholeNorth_add] at k
  simp only [raised_bent,wholeNorth_add,value_mean] at k
  unfold score
  linarith only [k]

#print axioms tangent
end BeamForm
end N18.Majority

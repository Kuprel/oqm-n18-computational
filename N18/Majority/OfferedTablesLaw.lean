import N18.Majority.OfferedTables

/-!
# The responses before and after the transfers

The three low and high terms are recovered separately for each of Alice's
outcomes. In the longitude average the offsets of the two low slots cancel
by translation invariance. Reflection then gives the second orientation.
-/
noncomputable section
namespace N18.Majority
open Real Wheel

namespace Offered

theorem north_density (c s t u z θ : ℝ) (α : Bool) :
    northDose c s t u α z θ = max ((aliceForm c s t u α).val z θ) 0 := by
  unfold northDose
  apply congrArg (fun r : ℝ => max r 0)
  cases α <;> simp [BeamForm.val,aliceForm,oriented,spin] <;> ring

theorem south_density (c s t u z θ : ℝ) (α : Bool) :
    (sourceAt c s t u z θ).side α = max (-(aliceForm c s t u α).val z θ) 0 := by
  unfold Source.side branch
  apply congrArg (fun r : ℝ => max r 0)
  cases α <;> simp [BeamForm.val,aliceForm,oriented,sourceAt,spin] <;> ring

def southTerm (A B : BeamForm) (β : Bool) (z θ : ℝ) :=
  max (-A.val z θ) 0 * hit (!(beamAnswer B z θ)) β

theorem south_periodic (A B : BeamForm) (β : Bool) (z : ℝ) :
    Function.Periodic (southTerm A B β z) (2*π) := by
  intro θ
  have h (P : BeamForm) : P.val z (θ+2*π) = P.val z θ := by
    simp only [BeamForm.val,cos_add_two_pi,sin_add_two_pi]
  have hb : beamAnswer B z (θ+2*π) = beamAnswer B z θ := by simp only [beamAnswer,h]
  simp only [southTerm,h,hb]

theorem south_limited (A B : BeamForm) (β : Bool) (z : ℝ) :
    Limited (southTerm A B β z) := by
  have cs : Limited cos := ⟨1,abs_cos_le_one⟩
  have sn : Limited sin := ⟨1,abs_sin_le_one⟩
  have h : Limited (A.val z) :=
    (((Limited.const _).mul cs).add ((Limited.const _).mul sn)).add (Limited.const _)
  have k : Limited (fun θ => -A.val z θ) := by
    simpa only [zero_sub] using (Limited.const 0).sub h
  exact (k.maximum (Limited.const 0)).mul
    (Limited.of_finite_choice (fun θ => !(beamAnswer B z θ)) (fun b => hit b β))

theorem south_shift (n : ℕ) [NeZero n] (A B : BeamForm) (β : Bool) (z χ : ℝ) :
    orbit n (fun q => southTerm A B β z (actual q + χ)) =
      longitude (southTerm A B β z) := by
  have hb := south_limited A B β z
  exact (orbit_actual (periodic_add (south_periodic A B β z) χ)
    (hb.pre (fun θ => θ+χ))).trans (phase_shift hb χ)

end Offered

namespace Observation
open Offered
variable {m n : ℕ} [NeZero n] {a : Design m n} {c s t u x : ℝ}
    {o : Corridor a c s} (w : Observation o t u)

omit [NeZero n] in
theorem dot_exact (h : 0 ≤ x ∧ x < 1) (α β : Bool) (B : BeamForm)
    (q : CircleIx n × Offset n) :
    ((a.slice h).outcomes w q α).dot
      (places (a.responseTest B β) x (a.slice h).angle (actual q)) =
      southTerm (aliceForm c s t u α) B β (zLow x) (actual q - (a.slice h).angle) +
      southTerm (aliceForm c s t u α) B β (zLow x) (actual q + (a.slice h).angle) +
      southTerm (aliceForm c s t u α) B β (zHigh x) (actual q) := by
  rw [a.response_dot h,Slice.outcomes,fromOutcomes,move_response]
  simp only [firstSource,secondSource,thirdSource,south_density,southTerm,low,high]

theorem south_exact (α β : Bool) (B : BeamForm) :
    w.southern α (a.responseTest B β) =
      wholeSouth (southTerm (aliceForm c s t u α) B β) := by
  rw [w.southern_eq,wholeSouth]
  refine height_congr fun x hx hk => ?_
  have h := And.intro hx hk
  rw [a.bySlice_eq _ h,Slice.chunk_eq]
  simp only [w.dot_exact h,(orbit n).add,sub_eq_add_neg,south_shift,
    orbit_actual (south_periodic (aliceForm c s t u α) B β (zHigh x)) (south_limited ..)]

theorem target_response (α β : Bool) (B : BeamForm) :
    w.target α (a.responseTest B β) = marginals (aliceForm c s t u α) B β := by
  rw [w.target_eq,w.south_exact,northernLaw_eq,marginals]
  simp only [north_density]
  rfl

theorem reply_identity (α β : Bool) (v : Direction) (δ : ℝ) :
    w.chosen α (fun p => hit (a.answer (rotateLabel δ p) v) β) =
      (marginals (aliceForm c s t u α) (bobForm v δ) β +
       marginals (aliceForm c s t u α) (bobForm v δ).flipped β)/2 := by
  rw [a.response_turn,chosen,symmetrize_eq,a.response_mirror,
    w.target_response,w.target_response]

#print axioms reply_identity
end Observation
end N18.Majority

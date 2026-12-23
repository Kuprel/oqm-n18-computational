import N18.Majority.Demand

/-! # Positivity of the selected law on tests with values in the unit interval -/
noncomputable section
namespace N18.Majority
open Wheel

variable {m n : ℕ} {a : Design m n} {c s t u x : ℝ}
    {o : Corridor a c s} (w : Observation o t u) (b : Slice a x)
    {f : Token → ℝ}

theorem Limited.orient {ι : Type} {v : ι → ℝ} (h : Limited v) (j : Bool) :
    Limited fun i => oriented j (v i) := by
  cases j
  · simpa only [oriented,Bool.false_eq_true,↓reduceIte,zero_sub] using (Limited.const 0).sub h
  · exact h

theorem Limited.dose {ι : Type} (c s t u : ℝ) (j : Bool) (z θ : ι → ℝ) (hz : Limited z) :
    Limited fun p => northDose c s t u j (z p) (θ p) :=
  (((Limited.const _).mul hz).add
    ((((Limited.const _).mul hz).add (((Limited.const _).mul (Limited.rad z)).mul
      (Limited.cosine θ))).orient _)).maximum (Limited.const 0)

theorem northernLaw_pos (c s t u : ℝ) (α : Bool) (hf : UnitRange f) :
    0 ≤ northernLaw c s t u α f := by
  rw [northernLaw_eq,height_eq]
  refine longitude.pos _ (Limited.expect _ _ ?_) (fun z => longitude.pos _ ?_ (fun θ =>
    mul_nonneg (le_max_right ..) (hf _).1))
  · exact (Limited.dose _ _ _ _ _ _ _ (fract_bounded.pre Prod.fst)).mul (hf.limited.pre _)
  · exact (Limited.dose _ _ _ _ _ _ _ (Limited.const _)).mul (hf.limited.pre _)

variable [NeZero n]

theorem Slice.chunk_bounds (α : Bool) (hf : UnitRange f) :
    0 ≤ b.chunk w α f ∧ b.chunk w α f ≤ b.part w fullSelection := by
  let g (q : CircleIx n × Offset n) :=
    (b.outcomes w q α).dot (places f x b.angle (actual q))
  have lower (q) : 0 ≤ g q := Weights.dot_nonneg
    ((b.feasible w q).nonneg α) (places_ok hf _ _ _).1
  have upper (q) : g q ≤ b.marginal w q fullSelection := by
    have h := Weights.dot_le ((b.feasible w q).nonneg α) (places_ok hf x b.angle (actual q))
    rw [← Weights.full _ x b.angle (actual q)] at h
    refine h.trans ?_
    cases α
    · exact le_add_of_nonneg_left (b.nonnegative w q full_ok true)
    · exact le_add_of_nonneg_right (b.nonnegative w q full_ok false)
  have L := b.limited_mass w full_ok
  have h := Limited.sandwich L lower upper
  exact ⟨mul_nonneg (by norm_num) ((orbit n).pos g h lower),
    mul_le_mul_of_nonneg_left ((orbit n).mono h L upper) (by norm_num)⟩

namespace Observation
theorem southern_pos (α : Bool) (hf : UnitRange f) : 0 ≤ w.southern α f := by
  let y := a.bySlice fun _ b => b.chunk w α f
  have lo (i) : 0 ≤ y (Int.fract i) := by
    have h := And.intro (Int.fract_nonneg i) (Int.fract_lt_one i)
    unfold y
    rw [a.bySlice_eq _ h]
    exact ((a.slice h).chunk_bounds w α hf).1
  have hi (i) : y (Int.fract i) ≤
      w.avg (fun v d => a.southCost v d fullSelection (Int.fract i)) := by
    have h := And.intro (Int.fract_nonneg i) (Int.fract_lt_one i)
    unfold y
    rw [a.bySlice_eq _ h]
    exact ((a.slice h).chunk_bounds w α hf).2.trans ((a.slice h).settled w full_ok)
  have r := (w.limited _ (fun v d _ => a.southCost_limited v d full_ok)).pre Int.fract
  exact longitude.pos _ (Limited.sandwich r lo hi) lo

theorem target_pos (α : Bool) (hf : UnitRange f) : 0 ≤ w.target α f :=
  add_nonneg (northernLaw_pos _ _ _ _ _ hf) (w.southern_pos α hf)

theorem north_lower (hf : UnitRange f) :
    northMass c s t u (onFace f .north) ≤ w.marginalLaw f := by
  rw [marginal_eq,target_eq,target_eq,add_add_add_comm,
    north_total (c_bounds o.left.accurate o.right.accurate o.mix).1.1]
  exact le_add_of_nonneg_right (add_nonneg (w.southern_pos _ hf) (w.southern_pos _ hf))

#print axioms target_pos
end Observation
end N18.Majority

import N18.Harmonic.Fold

/-!
# The density between two latitude knots

The sign indices are a positive factorization of the two cosine
coordinates. Summing them gives a function affine in the two
products. The same affine formula will accept the two full inner
products when the sines are put back in.
-/
noncomputable section
namespace N18.Harmonic
open Radial

def Law.value (l : Law) (j : Bool) (k t : K) (a b : ℝ) :=
  ((l.plus j k t:ℝ)*(1+a)+(l.minus j k t:ℝ)*(1-a)+
    (l.extra j k t:ℝ)*(1-b))/(2*U) +
  (if j then 0 else prob l.eps*rho (k,false,false)*rho (t,false,false))

theorem Law.value_nn (l : Law) (j : Bool) (k t : K) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : 0 ≤ l.value j k t a b := by
  obtain ⟨hm,hp⟩ := abs_le.mp ha
  have h₀ : 0 ≤ 1+a := by linarith only [hm]
  have h₁ := sub_nonneg.mpr hp
  have h₂ := sub_nonneg.mpr (abs_le.mp hb).2
  unfold value prob rho
  split <;> positivity

theorem Law.value_avg (l : Law) (j : Bool) (k t : K) (a b c d : ℝ) :
    l.value j k t a b + l.value j k t c d =
      2*l.value j k t ((a+c)/2) ((b+d)/2) := by
  unfold value
  ring

theorem Law.row_four (l : Law) (j : Bool) (i : Ix) (t : K) (x y : ℝ) :
    ∑ r, l.full j i (t,r) * phi x y r =
      l.value j i.1 t (sg i.2.1*x) (sg i.2.2*y) := by
  rw [sum_four]
  obtain ⟨k,(_|_),(_|_)⟩ := i
  all_goals cases j <;> simp [full,augmented,coeff,mat,value,phi,sg,rho,reserve] <;> ring

theorem Law.block_four (l : Law) (j : Bool) (k t : K) (x y u v : ℝ) :
    ∑ s, ∑ r, l.full j (k,s) (t,r) * phi x y s * phi u v r =
      l.value j k t (x*u) (y*v) := by
  have e (s : SignPair) :
      ∑ r, l.full j (k,s) (t,r)*phi x y s*phi u v r =
      phi x y s * l.value j k t (sg s.1*u) (sg s.2*v) := by
    rw [← l.row_four j (k,s) t,Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun r => ?_
    ring
  simp only [e]
  simp only [sum_four,value,phi,sg,Bool.false_eq_true,↓reduceIte]
  ring

def shell (x : E) (k : K) := lengthMass x*tent (Z x) k

theorem shell_nn (x : E) (k : K) : 0 ≤ shell x k :=
  mul_nonneg (length_nonneg x) ((tent_unit (Z_nn x) (Z_le x)).1 _)

def Law.surface (l : Law) (j : Bool) (x y : E) (a b : ℝ) :=
  ∑ k, ∑ t, (shell x k * shell y t) * l.value j k t a b

theorem Law.surface_nn (l : Law) (j : Bool) (x y : E) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : 0 ≤ l.surface j x y a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (shell_nn _ _) (shell_nn _ _)) (l.value_nn _ _ _ ha hb)

theorem Az.bySigns (A : Az) (m : Bool) (x : E) (k : K) (s : SignPair) :
    A.vec m x (k,s) = shell x k * phi (A.X m x) (A.V m x) s := by
  unfold vec F atomAt shell
  ring

theorem Law.surface_eq (l : Law) (j : Bool) (A : Az) (m : Bool) (x y : E) :
    l.surface j x y (A.X m x*A.X m y) (A.V m x*A.V m y) =
      joint (l.full j) (A.vec m x) (A.vec m y) := by
  rw [surface,joint,Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun k => ?_
  simp only [Fintype.sum_prod_type (α₁:=K) (α₂:=SignPair)]
  rw [Finset.sum_comm (s:=Finset.univ (α:=SignPair))]
  refine Fintype.sum_congr _ _ fun t => ?_
  rw [← l.block_four]
  simp only [Finset.mul_sum,A.bySigns]
  refine Fintype.sum_congr _ _ fun s => Fintype.sum_congr _ _ fun r => ?_
  ring

#print axioms Law.surface_eq
end N18.Harmonic

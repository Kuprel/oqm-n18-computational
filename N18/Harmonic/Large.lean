import N18.Harmonic.Features

/-!
# The large-cut grid inequality

An arbitrary fraction of the reserve can be moved into the matrix used
for the level checks. Restoring it gives the original law for every row.
-/
noncomputable section
namespace N18.Harmonic
open Pair

def joint (A : Matrix) (m n : Ix → ℝ) : ℝ := ∑ i, ∑ j, A i j * m i * n j

theorem outside_joint (A : Matrix) (m n a b : Ix → ℝ) :
    outside A m n a b = joint A a n + joint A m b - joint A a b := by
  simp only [outside,joint,mul_sub,mul_add,← mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem outside_inside (A : Matrix) (m n a b : Ix → ℝ) :
    outside A m n a b = joint A m n - joint A (m-a) (n-b) := by
  unfold outside joint
  simp only [← Finset.sum_sub_distrib]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  simp only [Pi.sub_apply]
  ring

theorem joint_augmented (l : Law) (r : ℝ) (m n : Ix → ℝ) :
    joint (augmented l r) m n =
      joint (coeff (l.mat false)) m n + r*prob l.eps*pairing rho m*pairing rho n := by
  unfold joint augmented pairing
  simp only [add_mul,Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  rw [mul_assoc (r*prob l.eps), Finset.sum_mul_sum,Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun j => ?_
  ring

theorem pairing_benefit (l : Law) (δ r : ℝ) (a : Ix → ℝ) :
    pairing (benefit l δ r) a = (1-r)*prob l.eps*(1+δ)*pairing rho a := by
  simp only [pairing,benefit,Finset.mul_sum, mul_assoc]

theorem restore (l : Law) {δ r : ℝ} (hr : r ≤ 1) {m a : Ix → ℝ}
    (hm : pairing rho m = 1) (ha : 0 ≤ pairing rho a) (hc : pairing rho a ≤ 1-δ) :
    pairing (benefit l δ r) a + outside (augmented l r) m m a a ≤
      outside (augmented l 1) m m a a := by
  simp only [outside_joint,joint_augmented,hm,pairing_benefit]
  have h := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (prob_nn l.eps)) ha)
    (sub_nonneg.mpr hc)
  linarith only [h]

def Law.full (l : Law) (s : Bool) : Matrix :=
  if s then coeff (l.mat true) else augmented l 1

def certifiedLarge (l : Law) (g : Grid) (δ : ℝ) (t : Tilt) : Prop :=
  ∀ x y, Good g x → Good g y → pairing rho (moment g x) ≤ 1-δ →
    ask g l t false x + ask g l t true y ≤
      outside (l.full false) (mean g) (mean g) (moment g x) (moment g x) +
      outside (l.full true) (mean g) (mean g) (moment g x) (moment g y)

theorem high_sound {l : Law} {g : Grid} {δ : ℕ} {t : Tilt} (h : Heights)
    (hg : Safe g l t) (hz : ∀ z ∈ g.lat, z.Normal) (hm : pairing rho (mean g) = 1)
    (ok : high l g δ t h = true) : certifiedLarge l g (prob δ) t := by
  intro x y hx hy hδ
  have p := levels_pay h hg hx hy ok
  have hp : h.portion ≤ 100 := by
    simp only [high,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1.2
  have ha : 0 ≤ pairing rho (moment g x) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (rho_nn i) (moment_nn hx hg.rays i)
  have e := restore l (percent_le hp) hm ha hδ
  simp only [shift,Bool.false_eq_true,↓reduceIte,add_zero,add_mul,one_mul,expect_add,
    moment_total g hz] at p
  unfold ask
  simp only [Law.full, Bool.false_eq_true,↓reduceIte]
  linarith only [p,e]

#print axioms high_sound
end N18.Harmonic

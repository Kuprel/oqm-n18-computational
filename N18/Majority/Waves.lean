import N18.Majority.SymmetricCuts

/-! # Two angular harmonics of the physical offer density -/
noncomputable section
namespace N18.Majority
open Real Fence
open Harmonic (SignPair phi sg sum_four U)

def wave (θ : ℝ) := phi (ax (cos θ)) (ay (cos θ))

theorem wave_bounds (θ : ℝ) (i : SignPair) : 0 ≤ wave θ i ∧ wave θ i ≤ 1 := by
  have h (x : ℝ) : |cos x / dil| ≤ 1 := by
    rw [abs_div,abs_of_pos (show 0 < dil by norm_num [dil]),div_le_one (by norm_num [dil])]
    exact (abs_cos_le_one x).trans (by norm_num [dil])
  exact Harmonic.phi_bounds (h θ) (by rw [ay,← cos_two_mul];exact h _) i

theorem harmonic_expectation (A B C x y : ℝ) :
    (∑ i : SignPair, (A+B*sg i.1+C*sg i.2)*phi x y i) = A+B*x+C*y := by
  simp only [sum_four,sg,phi,Bool.false_eq_true,↓reduceIte]
  ring

def block (K : Kernel) (i j : Pos) (x y : ℝ) :=
  ∑ p : SignPair, ∑ q : SignPair, K (i,p) (j,q) * wave x p * wave y q

theorem block_eval {K : Kernel} {i j : Pos} {A B C : ℝ}
    (h : ∀ p q : SignPair, K (i,p) (j,q) =
      A + B*sg p.1*sg q.1 + C*sg p.2*sg q.2) (x y : ℝ) :
    block K i j x y =
      A + B*ax (cos y)*ax (cos x) + C*ay (cos y)*ay (cos x) := by
  unfold block
  refine Eq.trans ?_ (harmonic_expectation A (B*ax (cos y)) (C*ay (cos y)) _ _)
  refine Fintype.sum_congr _ _ fun p => ?_
  simp only [h,mul_right_comm _ (wave x p),← Finset.sum_mul]
  unfold wave
  rw [harmonic_expectation,mul_right_comm B,mul_right_comm C]

theorem Model.coefficients (v : Model) (s : Bool) (i j : Pos) :
    ∃ A B C : ℝ, ∀ p q : SignPair, v.full s (i,p) (j,q) =
      A + B*sg p.1*sg q.1 + C*sg p.2*sg q.2 := by
  let t := v.entry s i j
  let r := if s then 0 else prob v.reserve*rho (i,false,false)*rho (j,false,false)
  refine ⟨((t.a:ℝ)+t.b+t.d)/U+r,((t.a:ℝ)-t.b)/U,-(t.d:ℝ)/U,?_⟩
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩
    <;> cases s <;> simp only [t,r,Model.full,augmented,coeff,Model.mat,sg,rho,reserveN,
      Bool.true_eq_false,Bool.false_eq_true,↓reduceIte] <;> push_cast <;> ring

theorem fold_x (x y : ℝ) :
    (ax (cos (y-x))+ax (cos (y- -x)))/2 = cos y*ax (cos x) := by
  rw [sub_neg_eq_add,cos_sub,cos_add]
  unfold ax
  ring

theorem fold_y (x y : ℝ) :
    (ay (cos (y-x))+ay (cos (y- -x)))/2 = (2*cos y^2-1)*ay (cos x) := by
  simp only [ay,← cos_two_mul,sub_neg_eq_add]
  rw [mul_sub,mul_add,cos_add,cos_sub]
  ring

theorem block_reflect (v : Model) (s : Bool) (i j : Pos) (x y : ℝ) :
    (block (v.full s) i j 0 (y-x) + block (v.full s) i j 0 (y- -x))/2 =
      block (v.full s) i j x y := by
  obtain ⟨A,B,C,h⟩ := v.coefficients s i j
  rw [block_eval h,block_eval h,block_eval h,cos_zero]
  have k := fold_x x y
  have e := fold_y x y
  unfold ax ay at *
  linear_combination B/dil*k + C/dil*e

#print axioms block_reflect
end N18.Majority

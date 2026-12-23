import N18.Majority.Five

/-! # The inverse moment matrix on the five offsets -/
noncomputable section
namespace N18.Majority.Five
open Real

theorem eval_add (v t : V) (u w c d : ℝ) :
    eval (v+t) u w c d = eval v u w c d + eval t u w c d := by
  simp only [eval,Pi.add_apply]
  ring

theorem eval_smul (k : ℝ) (v : V) (u w c d : ℝ) :
    eval (k • v) u w c d = k * eval v u w c d := by
  simp only [eval,Pi.smul_apply,smul_eq_mul]
  ring

def row (a : ℝ) : V →ₗ[ℝ] V where
  toFun := test a
  map_add' v w := by
    ext i
    fin_cases i <;> simp [test,eval_add,add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [test,eval_smul]

def mat (a : ℝ) : V →ₗ[ℝ] V where
  toFun f := ∑ j, f j • nodes a j
  map_add' v w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem row_mat (a : ℝ) (f : V) (i : Fin 5) :
    row a (mat a f) i = f i * diag a i := by
  change row a (∑ j, f j • nodes a j) i = _
  rw [map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  change ∑ j, f j * test a (nodes a j) i = _
  simp [diagonal]

theorem mat_inj {a : ℝ} (ha : good a) : Function.Injective (mat a) := by
  intro v w h
  ext i
  apply mul_right_cancel₀ (diag_pos ha i).ne'
  rw [← row_mat,← row_mat,h]

def weight (a y : ℝ) : V := fun i => test a (goal a y) i / diag a i

theorem mat_weight {a : ℝ} (ha : good a) (y : ℝ) :
    mat a (weight a y) = goal a y := by
  obtain ⟨f,hf⟩ := LinearMap.injective_iff_surjective.mp (mat_inj ha) (goal a y)
  have e : weight a y = f := by
    ext i
    change row a (goal a y) i / diag a i = f i
    rw [← hf,row_mat,mul_div_cancel_right₀ _ (diag_pos ha i).ne']
  rwa [e]

theorem sum_weight {a : ℝ} (ha : good a) (y : ℝ) (i : Fin 5) :
    ∑ j, weight a y j * moments 1 1 (pos a j) i = moments (r₁ a) (r₂ a) y i := by
  have h := congrFun (mat_weight ha y) i
  change (∑ j, weight a y j • nodes a j : V) i = _ at h
  rw [Finset.sum_apply] at h
  exact h

theorem total {a : ℝ} (ha : good a) (y : ℝ) : ∑ j, weight a y j = 1 := by
  simpa [moments] using sum_weight ha y 0

theorem rotated {a : ℝ} (ha : good a) (y z : ℝ) :
    (∑ j, weight a y j * cos (z + pos a j)) = r₁ a * cos (z+y) ∧
    (∑ j, weight a y j * cos (2*(z + pos a j))) = r₂ a * cos (2*(z+y)) := by
  have h1 := sum_weight ha y 1
  have h2 := sum_weight ha y 2
  have h3 := sum_weight ha y 3
  have h4 := sum_weight ha y 4
  simp [moments] at h1 h2 h3 h4
  have sep (c : ℝ) (f : V) :
      (∑ j, weight a y j * (c * f j)) = c * ∑ j, weight a y j * f j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  constructor
  · simp only [cos_add,mul_sub,Finset.sum_sub_distrib,
      sep]
    linarith only [congrArg (cos z*·) h1,congrArg (sin z*·) h2]
  · simp only [mul_add,cos_add,mul_sub,Finset.sum_sub_distrib,
      sep]
    linarith only [congrArg (cos (2*z)*·) h3,congrArg (sin (2*z)*·) h4]

#print axioms rotated
end N18.Majority.Five

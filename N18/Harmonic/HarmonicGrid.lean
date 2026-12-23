import N18.Harmonic.Centered

/-!
# The verified two-harmonic quadrature
-/
namespace N18.Harmonic.Angle
open Tiny

def twoCheck (m : ℕ) (q : List Ray) :=
  decide (720 ≤ m ∧ q.length = m+m) && centerOK q &&
    q.zipIdx.all (fun u =>
      accurate m 2 (2*u.2+1) (X u.1) && accurate m 4 (2*(2*u.2+1)) (Y u.1))

noncomputable section
open Real Quadrature

theorem two_sound {m : ℕ} {q : List Ray} (h : twoCheck m q = true) :
    Centered q ∧ Rule q dilation true := by
  simp only [twoCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm,hq⟩,hc⟩,hr⟩ := h
  have hp : 0 < m := by omega
  have a := (step_bounds hp).1
  have ha : step m ≤ 9/8000 := by
    have h₁ : (720:ℝ) ≤ m := by exact_mod_cast hm
    unfold step
    rw [div_le_iff₀ (by positivity)]
    linarith only [pi_lt_d2,h₁]
  have hd : |2*step m| ≤ 9/4000 := by rw [abs_le];constructor <;> linarith
  refine ⟨centers hc,rule_two hq hp (centers hc) dil_ge hd ?_⟩
  intro i hi
  let r := q.getD i default
  have hm' : r ∈ q := by
    rw [show r = q[i] from List.getD_eq_getElem q default hi]
    exact List.getElem_mem hi
  have hv := (centers hc).valid _ hm'
  have ht := List.all_eq_true.mp hr _ (get_index hi)
  simp only [Bool.and_eq_true] at ht
  have hX : |(X r:ℝ)/U| ≤ 1 := by rw [X_div];exact coord_range hv.1
  have hY : |(Y r:ℝ)/U| ≤ 1 := by rw [Y_div];exact coord_range hv.2
  have h₂ : |((2:ℕ):ℝ)*step m| ≤ 1/100 := by push_cast;linarith
  have h₄ : |((4:ℕ):ℝ)*step m| ≤ 1/100 := by push_cast;rw [abs_le];constructor <;> linarith
  have e := ratio_ok (i:=2*i+1) (j:=2) ht.1 hp (by omega) (by omega) h₂ hX
  have f := ratio_ok (i:=2*(2*i+1)) (j:=4) ht.2 hp (by omega) (by omega) h₄ hY
  rw [X_div] at e
  rw [Y_div] at f
  push_cast at e f
  rw [show (2*(i:ℝ)+1)*step m = step m+i*(2*step m) by ring] at e
  rw [show (2*(2*(i:ℝ)+1))*step m = 2*(step m+i*(2*step m)) by ring,
    show (4:ℝ)*step m = 2*(2*step m) by ring] at f
  exact ⟨e,f⟩

#print axioms two_sound
end
end N18.Harmonic.Angle

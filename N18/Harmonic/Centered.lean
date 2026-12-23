import N18.Harmonic.Rounding
import N18.Harmonic.Curve

/-!
# Checking centering, reflection and second moments
-/
namespace N18.Harmonic.Angle
open Tiny

def isRay (r : Ray) := decide (r.x ≤ 2*U ∧ r.y ≤ 2*U)

def reflectOK (q : List Ray) :=
  (q.map (fun r => (-X r, Y r))) == q.reverse.map (fun r => (X r,Y r))

def squareOK (q : List Ray) (p : Ray → ℤ) :=
  decide ((q.length:ℤ)*U*U ≤ 3*isum q (fun r => p r*p r))

def centerOK (q : List Ray) :=
  decide (0 < q.length) && q.all isRay && reflectOK q && (isum q Y == 0) &&
    squareOK q X && squareOK q Y

noncomputable section
open Real Finset Quadrature

theorem X_real (r : Ray) : (X r:ℝ) = (U:ℝ)*r.X := by
  unfold X Ray.X unitCoord
  rw [mul_div_cancel₀ _ u_pos.ne']
  push_cast
  rfl

theorem Y_real (r : Ray) : (Y r:ℝ) = (U:ℝ)*r.Y := by
  unfold Y Ray.Y unitCoord
  rw [mul_div_cancel₀ _ u_pos.ne']
  push_cast
  rfl

theorem X_div (r : Ray) : (X r:ℝ)/U = r.X := by
  rw [X_real,mul_div_cancel_left₀ _ u_pos.ne']

theorem Y_div (r : Ray) : (Y r:ℝ)/U = r.Y := by
  rw [Y_real,mul_div_cancel_left₀ _ u_pos.ne']

variable {q : List Ray}

theorem reflect_sum (he : reflectOK q = true) (f : Test) :
    onGrid q (fun x y => f (-x) y) = onGrid q f := by
  let g : ℤ × ℤ → ℝ := fun p => f ((p.1:ℝ)/U) ((p.2:ℝ)/U)
  unfold reflectOK at he
  have e := congrArg (fun l => total l g) (beq_iff_eq.mp he)
  simpa only [onGrid,total,List.map_map,Function.comp_def,g,Int.cast_neg,neg_div,X_div,Y_div,
    List.map_reverse,List.sum_reverse] using e

theorem square_bound (p : Ray → ℤ) (f : Ray → ℝ) (he : ∀ r, (p r:ℝ) = (U:ℝ)*f r)
    (h : squareOK q p = true) :
    (q.length:ℝ) ≤ 3 * total q (fun r => f r*f r) := by
  have hd : (q.length:ℝ)*U*U ≤ 3*(isum q (fun r => p r*p r):ℝ) := by
    exact_mod_cast (of_decide_eq_true h : (q.length:ℤ)*U*U ≤ 3*isum q (fun r => p r*p r))
  simp only [isum_cast,Int.cast_mul,he,show ∀ x : ℝ, U*x*(U*x)=(U:ℝ)^2*(x*x) by intro;ring,
    total_mul_left] at hd
  apply le_of_mul_le_mul_left _ (pow_pos u_pos 2)
  linarith only [hd]

theorem centers (h : centerOK q = true) : Centered q := by
  simp only [centerOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,hr⟩,he⟩,hy⟩,hx⟩,hz⟩ := h
  refine ⟨hp,fun r h => by
    unfold Ray.Valid;exact of_decide_eq_true (List.all_eq_true.mp hr r h),reflect_sum he,?_,
    square_bound X _ X_real hx,square_bound Y _ Y_real hz⟩
  have a : (isum q Y:ℝ) = 0 := by rw [hy,Int.cast_zero]
  simp only [isum_cast,Y_real,total_mul_left] at a
  exact (mul_eq_zero.mp a).resolve_left u_pos.ne'

theorem get_index {α : Type} [Inhabited α] {q : List α} {i : ℕ} (hi : i < q.length) :
    (q.getD i default,i) ∈ q.zipIdx := by
  rw [List.getD_eq_getElem _ _ hi]
  have h : i < (q.zipIdx 0).length := by simpa using hi
  have e := List.getElem_zipIdx h
  rw [Nat.zero_add] at e
  rw [← e]
  exact List.getElem_mem h

end
end N18.Harmonic.Angle

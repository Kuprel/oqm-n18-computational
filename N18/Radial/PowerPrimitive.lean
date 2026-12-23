import N18.Radial.PowerList

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Power

def primitiveFrom : ℕ → P → P
  | _,[] => []
  | n,c::p => (c/((n:ℚ)+1)) :: primitiveFrom (n+1) p

def primitive (p : P) := (0:ℚ)::primitiveFrom 0 p

theorem primitive_aux (n : ℕ) (p : P) (x : ℝ) :
    HasDerivAt (fun t => t^(n+1)*val t (primitiveFrom n p)) (x^n*val x p) x := by
  induction p generalizing n with
  | nil => simpa [primitiveFrom,val] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    let c := (a:ℝ)/((n:ℝ)+1)
    have h : HasDerivAt (fun t : ℝ => t^(n+1)*c) (x^n*(a:ℝ)) x := by
      have k := ((hasDerivAt_id' x).pow (n+1)).mul_const c
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one] at k
      have e : ((n:ℝ)+1)*x^n*c = x^n*(a:ℝ) := by
        unfold c
        field_simp
      rw [e] at k
      exact k
    have he (t : ℝ) : t^(n+1)*val t (primitiveFrom n (a::p)) =
        t^(n+1)*c + t^(n+1+1)*val t (primitiveFrom (n+1) p) := by
      rw [primitiveFrom,val,pow_succ t (n+1)]
      unfold c
      push_cast
      ring
    simp_rw [he]
    rw [val,show x^n*((a:ℝ)+x*val x p) = x^n*(a:ℝ)+x^(n+1)*val x p by
      rw [pow_succ]; ring]
    exact h.add (ih (n+1))

theorem primitive_deriv (p : P) (x : ℝ) :
    HasDerivAt (fun t => val t (primitive p)) (val x p) x := by
  simpa only [primitive,val,Rat.cast_zero,zero_add,pow_one,pow_zero,one_mul]
    using primitive_aux 0 p x

end Power

end
end N18.Interpolation.LabelLaw.Ball

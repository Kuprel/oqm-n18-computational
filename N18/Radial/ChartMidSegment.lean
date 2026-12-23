import N18.Radial.ChartMidHeight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chart.Lattice

theorem blend_integral (x y p q : ℝ) :
    (∫ t in (0:ℝ)..1, blend t x y * blend t p q) =
      (2*x*p+x*q+y*p+2*y*q)/6 := by
  let a := x*p
  let b := x*q+y*p-2*x*p
  let c := (y-x)*(q-p)
  have e (t : ℝ) : blend t x y * blend t p q = (a+b*t) + c*t^2 := by
    unfold blend a b c
    ring
  have h (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_add (h (fun t => a+b*t) (by fun_prop))
    (h (fun t => c*t^2) (by fun_prop)),
    intervalIntegral.integral_add (h (fun _ => a) (by fun_prop))
    (h (fun t => b*t) (by fun_prop)), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_pow]
  norm_num [a,b,c]
  ring

def segment (l r : ℚ) (j k : Fin 22) :=
  let x := heightQ j l
  let y := heightQ j r
  let p := heightQ k l
  let q := heightQ k r
  (r-l) * ((2*x*p+x*q+y*p+2*y*q)/6)

theorem height_local (j k : Fin 22) (i : Fin 13) :
    (∫ x in (z i.val:ℝ)..(z (i.val+1):ℝ), height j x * height k x) =
      (segment (z i.val) (z (i.val+1)) j k:ℝ) := by
  let l : ℝ := z i.val
  let r : ℝ := z (i.val+1)
  have hl : l ≤ r := (Rat.cast_le.mpr (breaks i).2.1.le)
  have h := intervalIntegral.mul_integral_comp_mul_add
    (a:=0) (b:=1) (f:=fun x => height j x * height k x) (r-l) l
  rw [mul_zero,zero_add,mul_one,sub_add_cancel] at h
  have eq : (∫ t in (0:ℝ)..1, height j ((r-l)*t+l) * height k ((r-l)*t+l)) =
      (∫ t in (0:ℝ)..1, blend t (height j l) (height j r) * blend t (height k l) (height k r)) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    have h₁ : l ∈ Icc l r := ⟨le_rfl,hl⟩
    have h₂ : r ∈ Icc l r := ⟨hl,le_rfl⟩
    rw [show (r-l)*t+l = blend t l r by unfold blend; ring,
      affine j i h₁ h₂ ht,affine k i h₁ h₂ ht]
  rw [← h,eq,blend_integral]
  simp only [segment,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,
    heightQ_spec,l,r]

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

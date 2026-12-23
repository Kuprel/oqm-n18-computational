import N18.Radial.ChartRotated

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Distance


theorem track {F G : Jet} (f : F.Smooth) (g : G.Smooth) {x y : Point}
    (hx : x ∈ cube Pair) (hy : y ∈ cube Pair) (a b : ℝ) :
    ∃ z ∈ cube Pair, a*(F.val y-F.val x)+b*(G.val y-G.val x) =
      a*linear (F.grad z) (y-x)+b*linear (G.grad z) (y-x) := by
  have k := (f.scale a).add (g.scale b)
  let R := (F.scale a).add (G.scale b)
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun s => R.val (line x y s))
    (fun s => linear (R.grad (line x y s)) (y-x)) zero_lt_one
    (fun s hs => (k x hx y hy s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (k x hx y hy s (Ioo_subset_Icc_self hs)).1)
  refine ⟨_,in_cube hx hy (Ioo_subset_Icc_self ht),?_⟩
  simp only [line_right,line_left,sub_zero,div_one,R,Jet.add,Jet.scale,
    linear_add,linear_scale] at e
  linarith only [e]

theorem step_sq {a b c d r v : ℝ} (u : c^2+d^2 = 1) (h : |v| ≤ r)
    (e : a*a+b*b = a*(d*v)+b*(-c*v)) : a^2+b^2 ≤ r^2 := by
  have g : (a*d-b*c)^2 ≤ a^2+b^2 := by
    have z : (a*d-b*c)^2+(a*c+b*d)^2 = a^2+b^2 := by
      linear_combination (a^2+b^2)*u
    linarith only [z,sq_nonneg (a*c+b*d)]
  have f : v^2 ≤ r^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [g,f,sq_nonneg (a*d-b*c-v),e]

theorem bound {F G : Jet} (f : F.Smooth) (g : G.Smooth)
    {x y : Point} (hx : x ∈ cube Pair) (hy : y ∈ cube Pair)
    {r : ℝ} {ω : Point → Point} (h : ∀ z ∈ cube Pair, |linear (ω z) (y-x)| ≤ r)
    (hfg : ∀ z ∈ cube Pair, F.val z^2+G.val z^2=1)
    (df : ∀ z ∈ cube Pair, ∀ i, F.grad z i = G.val z*ω z i)
    (dg : ∀ z ∈ cube Pair, ∀ i, G.grad z i = -F.val z*ω z i) :
    (F.val y-F.val x)^2+(G.val y-G.val x)^2 ≤ r^2 := by
  obtain ⟨z,hz,e⟩ := track f g hx hy (F.val y-F.val x) (G.val y-G.val x)
  rw [show F.grad z = fun i => G.val z*ω z i from funext (df z hz),
    show G.grad z = fun i => -F.val z*ω z i from funext (dg z hz),
    linear_scale,linear_scale] at e
  exact step_sq (hfg z hz) (h z hz) e

end Distance
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

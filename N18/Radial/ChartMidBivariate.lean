import N18.Radial.ChartMidScales
import N18.Radial.ChartThree

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

/-- Separate Fourier degrees in latitude and longitude. -/
structure BiSpec (N : ℕ) (f : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous f.uncurry
  lon : ∀ t, Spectrum N (f t)
  lat : ∀ t, Spectrum N (fun x => f x t)

namespace BiSpec
variable {m n : ℕ} {f g : ℝ → ℝ → ℝ}

theorem const (c : ℝ) : BiSpec n (fun _ _ => c) :=
  ⟨continuous_const,fun _ => Spectrum.const c,fun _ => Spectrum.const c⟩

theorem shrink (h : BiSpec n f) (hle : n ≤ m) : BiSpec m f :=
  ⟨h.cont,fun t => (h.lon t).shrink hle,fun t => (h.lat t).shrink hle⟩

theorem sum (h : BiSpec n f) (k : BiSpec n g) : BiSpec n (fun x y => f x y + g x y) :=
  ⟨h.cont.add k.cont,fun t => (h.lon t).sum (k.lon t),fun t => (h.lat t).sum (k.lat t)⟩

theorem times (h : BiSpec n f) (c : ℝ) : BiSpec n (fun x y => c * f x y) :=
  ⟨continuous_const.mul h.cont,fun t => (h.lon t).times _,fun t => (h.lat t).times _⟩

theorem mul (h : BiSpec n f) (k : BiSpec m g) :
    BiSpec (n+m) (fun x y => f x y * g x y) :=
  ⟨h.cont.mul k.cont,fun t => (h.lon t).mul (k.lon t),fun t => (h.lat t).mul (k.lat t)⟩

theorem sin_x : BiSpec 1 (fun x _ => sin x) :=
  ⟨continuous_sin.comp continuous_fst,fun _ => Spectrum.const _,
    fun _ => by rw [show (fun x => sin x) = si 1 by funext x; simp [si]]; exact Spectrum.sine (N:=1) 1 (by norm_num)⟩

theorem cos_x : BiSpec 1 (fun x _ => cos x) :=
  ⟨continuous_cos.comp continuous_fst,fun _ => Spectrum.const _,
    fun _ => by rw [show (fun x => cos x) = co 1 by funext x; simp [co]]; exact Spectrum.cosine (N:=1) 1 (by norm_num)⟩

theorem proj (c t : ℝ) (a : Bool) : BiSpec 1 (coord c t a) := by
  let u := transverse c t a
  have h : BiSpec 1 (fun x y => u*cos x*cos y) := by
    refine ⟨by unfold Function.uncurry; fun_prop,fun x => ?_,fun y => ?_⟩
    · exact ((cos_x.lat 0).times (u*cos x))
    · simpa only [mul_comm (cos y), ← mul_assoc] using
        (((cos_x.lat 0).times u).times (cos y))
  exact (sin_x.times _).sum h

theorem eval (h : BiSpec 1 f) (p : Power.P) (hp : p.length ≤ n+1) :
    BiSpec n (fun x y => Power.val (f x y) p) := by
  induction p generalizing n with
  | nil => exact const _
  | cons a p ih =>
    cases n with
    | zero =>
      simp at hp
      simp only [hp,Power.val,mul_zero,add_zero]
      exact const _
    | succ n =>
      simp at hp
      have h₁ := h.mul (ih hp)
      rw [Nat.add_comm] at h₁
      exact (const _).sum h₁

end BiSpec

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

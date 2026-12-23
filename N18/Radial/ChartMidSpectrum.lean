import N18.Radial.ChartMidTone

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

def co (j : ℤ) (x : ℝ) := cos (j*x)
def si (j : ℤ) (x : ℝ) := sin (j*x)

/-- A trigonometric polynomial with no frequencies outside [-N,N]. -/
inductive Spectrum (N : ℕ) : (ℝ → ℝ) → Prop
  | cosine (j : ℤ) (h : |j| ≤ N) : Spectrum N (co j)
  | sine (j : ℤ) (h : |j| ≤ N) : Spectrum N (si j)
  | sum {f g} : Spectrum N f → Spectrum N g → Spectrum N (fun x => f x + g x)
  | times (a : ℝ) {f} : Spectrum N f → Spectrum N (fun x => a * f x)

namespace Spectrum

variable {N M : ℕ} {f g : ℝ → ℝ}

theorem cont (h : Spectrum N f) : Continuous f := by
  induction h with
  | cosine => unfold co; fun_prop
  | sine => unfold si; fun_prop
  | sum _ _ p q => exact p.add q
  | times _ _ p => exact continuous_const.mul p

theorem const (a : ℝ) : Spectrum N (fun _ => a) := by
  simpa [co] using (cosine (N:=N) 0 (by simp)).times a

theorem diff (h : Spectrum N f) (k : Spectrum N g) :
    Spectrum N (fun t => f t - g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.sum (k.times (-1))

theorem shrink (h : Spectrum N f) (hN : N ≤ M) : Spectrum M f := by
  induction h with
  | cosine j e => exact cosine _ (e.trans (Int.ofNat_le.mpr hN))
  | sine j e => exact sine _ (e.trans (Int.ofNat_le.mpr hN))
  | sum _ _ p q => exact p.sum q
  | times a _ p => exact p.times a

theorem translate (h : Spectrum N f) (a : ℝ) : Spectrum N (fun x => f (a+x)) := by
  induction h with
  | cosine j e =>
    simpa only [co,si,mul_add,cos_add] using
      ((cosine j e).times (co j a)).diff ((sine j e).times (si j a))
  | sine j e =>
    simpa only [co,si,mul_add,sin_add] using
      ((cosine j e).times (si j a)).sum ((sine j e).times (co j a))
  | sum _ _ p q => exact p.sum q
  | times a _ p => exact p.times a

end Spectrum

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

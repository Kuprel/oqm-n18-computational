import N18.Radial.ChartMidStrip
import N18.Radial.ChartMidHead

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

def index8 : Fin 2 × Fin 4 ≃ Fin 8 := finProdFinEquiv

abbrev Choice := Bool → Bool

namespace Strip

variable (L : Strip)

def branch (k : Choice) : Branch := ⟨L.straight,L.positive,k⟩

def waves (x y : ℝ) : V 8 :=
  fun p => L.shape (index8.symm p).1 x * tone (index8.symm p).2 y

def localVec (w : Site) (k : Choice) (x y : ℝ) : V 9 :=
  head ((L.branch k).level w x y) (L.waves x y)

theorem waves_eq (x y : ℝ) (i : Fin 2) (j : Fin 4) :
    L.waves x y (index8 (i,j)) = L.shape i x * tone j y := by
  simp [waves]

theorem tone_spec (j : Fin 4) : BiSpec 4 (fun _ y => tone j y) := by
  refine ⟨(tone_cont j).comp continuous_snd,fun t => ?_,fun t => Spectrum.const _⟩
  have h : |(frequency j:ℤ)| ≤ ((4:ℕ):ℤ) := by
    fin_cases j <;> norm_num [frequency]
  rw [show tone j = co (frequency j) by funext x; simp [co,tone]]
  exact Spectrum.cosine _ h

variable (w : Site) (k : Choice)

theorem local_spec (i : Fin 9) :
    BiSpec 80 (fun x y => L.localVec w k x y i) := by
  cases i using Fin.cases with
  | zero => exact (L.branch k).spec w
  | succ i =>
    have h := (L.shape_spec (index8.symm i).1).mul (tone_spec (index8.symm i).2)
    exact h.shrink (by decide)

variable {w}

theorem local_bound (h : w.Valid) (x y : ℝ) (i : Fin 9) :
    |L.localVec w k x y i| ≤ 50 := by
  cases i using Fin.cases with
  | zero => exact ((L.branch k).bound h x y).trans (by norm_num)
  | succ i =>
    change |L.shape (index8.symm i).1 x * tone (index8.symm i).2 y| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (L.shape_bound _ _)

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

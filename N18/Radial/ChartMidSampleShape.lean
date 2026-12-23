import N18.Radial.ChartMidSpecimen
import N18.Radial.ChartMidBranchWords
import N18.Radial.ChartMidWaves

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

theorem twice_near {x : ℤ} {y k : ℝ} (h : Near x (cos y) k) (hk : k ≤ 100) :
    Near (twice x) (cos (2*y)) (2+6*k) := by
  have e := h.bound (abs_cos_le_one _) (N:=2) (le_trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk tick_pos.le)) (by norm_num [tick,unit]))
  have u := h.mul h (abs_cos_le_one _) e
  have t : Near MidCalc.unit 1 0 := by simp [Near]
  have p := (u.add u).sub t
  rw [MidCalc.twice,two_mul,cos_two_mul,two_mul,sq]
  exact p.mono (by linarith)

theorem tones_near {x : ℤ} {y : ℝ} (h : Near x (cos y) 16) (j : Fin 4) :
    Near ((tones x).get j) (tone j y) 600 := by
  have e := twice_near h (by norm_num)
  have f := twice_near e (by norm_num)
  rw [show 2*(2*y)=4*y by ring] at f
  fin_cases j
  · norm_num [Tones.get,tones,tone,frequency,Near,tick,unit,MidCalc.real]
  · simpa [Tones.get,tones,tone,frequency] using h.mono (by norm_num : (16:ℝ) ≤ 600)
  · simpa [Tones.get,tones,tone,frequency] using e.mono (by norm_num : (2+6*16:ℝ) ≤ 600)
  · simpa [Tones.get,tones,tone,frequency] using f.mono
      (by norm_num : (2+6*(2+6*16):ℝ) ≤ 600)

namespace Strip

variable (L : Strip)

def scaleQ : ℚ := 1 / ((catalogue L.right).m - (catalogue L.left).m)
def offsetQ := -(catalogue L.left).m * L.scaleQ

def steps : MidCalc.Interval := ⟨Fixed.Circle.round L.scaleQ,Fixed.Circle.round L.offsetQ⟩

theorem scale_bound : |(L.scaleQ:ℝ)| ≤ 25 := by
  have h := L.width.2.2
  unfold scaleQ
  push_cast
  change |1/(L.hi-L.lo)| ≤ 25
  have e : 0 < L.hi-L.lo := by linarith
  rw [abs_of_pos (by positivity : 0 < 1/(L.hi-L.lo)),div_le_iff₀ e]
  linarith only [h]

theorem fraction_eq (x : ℝ) :
    L.z x = (L.scaleQ:ℝ)*x + (L.offsetQ:ℝ) := by
  unfold offsetQ scaleQ z Lattice.frac Lattice.low Lattice.high left right
  push_cast
  ring

theorem fraction_near {x : ℤ} {a : ℝ} (h : Near x (sin a) 16) :
    Near (L.steps.fraction x) (L.z (sin a)) 404 := by
  have e := h.bound (abs_sin_le_one _) (N:=2) (by norm_num [tick,unit])
  rw [L.fraction_eq]
  exact (((rounded L.scaleQ).mul h L.scale_bound e).add
    (rounded L.offsetQ)).mono (by norm_num)

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

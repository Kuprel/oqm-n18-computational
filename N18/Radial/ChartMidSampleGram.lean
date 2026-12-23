import N18.Radial.ChartMidSampleShape
import N18.Radial.ChartMidJacobian

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real MidCalc

theorem specimen_eq (v : Specimen) (i : Fin 2) (j : Fin 4) :
    v.get (index8 (i,j)).succ =
      product (if i = 0 then unit-v.f else v.f) (v.p.get j) := by
  fin_cases i <;> fin_cases j <;> rfl

namespace Strip
variable (L : Strip) {v : Specimen} {x y : ℝ} {w : Site} {k : Choice}

structure Fitted (v : Specimen) (w : Site) (k : Choice) (x y : ℝ) : Prop where
  lat : Near v.f (L.z (sin x)) 404
  tones : ∀ j, Near (v.p.get j) (tone j y) 600
  demand : Near v.demand ((L.branch k).level w x y) 138000

variable {L}

theorem Fitted.near (h : L.Fitted v w k x y) (i : Fin 9) :
    Near (v.get i) (L.localVec w k x y i) 138000 := by
  cases i using Fin.cases with
  | zero => exact h.demand
  | succ i =>
    obtain ⟨⟨a,b⟩,rfl⟩ := index8.surjective i
    rw [specimen_eq]
    have hs : Near (if a=0 then unit-v.f else v.f) (L.shape a x) 404 := by
      unfold shape
      split
      · have u : Near unit 1 0 := by simp [Near]
        exact (u.sub h.lat).mono (by norm_num)
      · exact h.lat
    have ht := h.tones b
    have hu := ht.bound (show |tone b y| ≤ 1 from abs_cos_le_one _) (N:=2)
      (by norm_num [tick,unit])
    change Near _ (L.waves x y (index8 (a,b))) _
    rw [waves_eq]
    exact (hs.mul ht (L.shape_bound _ _) hu).mono (by norm_num)

theorem Fitted.gram {c : ℤ} (h : L.Fitted v w k x y) (hw : w.Valid)
    (hc : Near c (cos x) 16) (i j : Fin 9) :
    Near (product (product (v.get i) (v.get j)) c) (L.integrand w k i j x y) 15000000 := by
  have hi := h.near i
  have hj := h.near j
  have u := L.local_bound k hw x y i
  have t := L.local_bound k hw x y j
  have p := hi.mul hj u (hj.bound t (N:=51) (by norm_num [tick,unit]))
  have q : |L.localVec w k x y i * L.localVec w k x y j| ≤ 50*50 := by
    rw [abs_mul]
    exact mul_le_mul u t (abs_nonneg _) (by norm_num)
  have a := hc.bound (abs_cos_le_one _) (N:=101/100) (by norm_num [tick,unit])
  exact (p.mul hc q a).mono (by norm_num)

end Strip

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

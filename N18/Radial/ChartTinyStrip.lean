import N18.Radial.ChartTinyInverse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Curvature Real Mesh


theorem unitLaw_le {a b : ℝ} (h : a ≤ b) : unitLaw.real (Icc a b) ≤ b-a := by
  rw [unitLaw,measureReal_restrict_apply measurableSet_Icc]
  exact (measureReal_mono Set.inter_subset_left (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans (volume_real_Icc_of_le h).le

theorem area_le {D : Rotation} {a b α β : ℝ} (h : a ≤ b) (h' : α ≤ β) :
    uniform.real (rect D ⁻¹' (Icc a b ×ˢ Icc α β)) ≤ (b-a)*(β-α) := by
  rw [(rect_law D).measureReal_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, measureReal_prod_prod]
  exact mul_le_mul (unitLaw_le h) (unitLaw_le h') measureReal_nonneg (sub_nonneg.mpr h)

/-- A one-sided chart around a root. The coordinate is distance from the
root measured in units of the original projection, before normalizing the
tilted direction. The two angular endpoints are in units of π. -/
structure Strip where
  D : Rotation
  k : ℝ
  r : ℝ
  σ : ℝ
  α : ℝ
  β : ℝ
  pos : 0 < k
  unit : σ = 1 ∨ σ = -1
  ord : α ≤ β

namespace Strip
variable (S : Strip)

def y (R : Frame) := S.σ * (S.k * (rect S.D R).1 - S.r)

def angle (R : Frame) := (rect S.D R).2

def band (a b : ℝ) :=
  {R | S.y R ∈ Icc a b ∧ S.angle R ∈ Icc S.α S.β}

def weight := (S.β-S.α)/S.k

theorem weight_nn : 0 ≤ S.weight := div_nonneg (sub_nonneg.mpr S.ord) S.pos.le

theorem y_cont : Continuous S.y :=
  continuous_const.mul ((continuous_const.mul S.D.continuous_along.abs).sub continuous_const)

theorem y_int : Integrable S.y uniform := continuous_integrable S.y_cont

theorem angle_meas : Measurable S.angle := (rect_meas S.D).snd

theorem band_meas (a b : ℝ) : MeasurableSet (S.band a b) :=
  (S.y_cont.measurable measurableSet_Icc).inter (S.angle_meas measurableSet_Icc)

theorem projected (R : Frame) :
    S.k * (rect S.D R).1 = S.r + S.σ*S.y R := by
  unfold y
  rcases S.unit with h|h <;> rw [h] <;> ring

theorem mass {a b : ℝ} (h : a ≤ b) :
    uniform.real (S.band a b) ≤ S.weight*(b-a) := by
  have box {u v : ℝ} (huv : v-u = b-a)
      (he : ∀ R, S.y R ∈ Icc a b → S.k*(rect S.D R).1 ∈ Icc u v) :
      uniform.real (S.band a b) ≤ S.weight*(b-a) := by
    have h' : u/S.k ≤ v/S.k :=
      div_le_div_of_nonneg_right (by linarith only [h,huv]) S.pos.le
    have sub : S.band a b ⊆ rect S.D ⁻¹' (Icc (u/S.k) (v/S.k) ×ˢ Icc S.α S.β) := by
      intro R hR
      obtain ⟨l,r⟩ := he R hR.1
      rw [mul_comm] at l r
      exact ⟨⟨(div_le_iff₀ S.pos).mpr l,(le_div_iff₀ S.pos).mpr r⟩,hR.2⟩
    refine ((measureReal_mono sub).trans (area_le h' S.ord)).trans_eq ?_
    rw [← sub_div,huv,weight]
    ring
  rcases S.unit with e|e
  · refine box (u := S.r+a) (v := S.r+b) (by ring) fun R hR => ?_
    rw [S.projected,e,one_mul]
    exact ⟨add_le_add_right hR.1 _,add_le_add_right hR.2 _⟩
  · refine box (u := S.r-b) (v := S.r-a) (by ring) fun R hR => ?_
    rw [S.projected,e,neg_one_mul,← sub_eq_add_neg]
    exact ⟨sub_le_sub_left hR.2 _,sub_le_sub_left hR.1 _⟩

/-- Upper distribution estimate for any subset, including selections
with no regularity along individual meridians. -/
theorem distribution {A : Set Frame} {a b : ℝ} (h : A ⊆ S.band a b)
    (t : ℝ) (ht : 0 ≤ t) :
    (uniform.restrict A).real {R | S.y R - a < t} ≤ S.weight*t := by
  have hm : MeasurableSet {R | S.y R - a < t} :=
    measurableSet_lt (S.y_cont.measurable.sub measurable_const) measurable_const
  rw [measureReal_restrict_apply hm]
  have sub : {R | S.y R - a < t} ∩ A ⊆ S.band a (a+t) := by
    intro R hR
    refine ⟨⟨(h hR.2).1.1,?_⟩,(h hR.2).2⟩
    linarith only [show S.y R-a < t from hR.1]
  refine (measureReal_mono sub).trans ?_
  simpa only [add_sub_cancel_left] using S.mass (le_add_of_nonneg_right (a := a) ht)

end Strip

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

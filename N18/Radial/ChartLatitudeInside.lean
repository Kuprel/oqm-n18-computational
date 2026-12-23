import N18.Radial.ChartLatitudeDirectReserve

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Series
open Mesh Real


set_option maxRecDepth 4096 in
theorem Block.closedPlace {B : Block} (h : B.valid = true) {c t : ℝ} (hd : t ∈ Icc (rad B.t₀) (rad B.t₁))
    (he : c ∈ Icc (rad B.c₀) (rad B.c₁)) (ep : B.polar = true ↔ 99/100 ≤ t) :
    ∃ u, Range u B ∧ Place u c t := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨e,hT⟩,hC⟩ := h
  obtain ⟨ht,hb,hc,_⟩ := of_decide_eq_true e
  have hw : arcsin t ∈ Icc (angle B.t₀) (angle B.t₁) :=
    ⟨arcsin_le_arcsin hd.1,arcsin_le_arcsin hd.2⟩
  obtain ⟨w,hw₀,hz,hy⟩ := Series.cross (a:=B.t₀) (b:=B.t₁) (l:=B.ts) (d:=B.dt) (z:=arcsin t) (test:=Series.near) (f:=angle) near_spec hT (angle_lt ht hb) hw
  obtain ⟨v,hv₀,hr,hx⟩ := Series.cross (a:=B.c₀) (b:=B.c₁) (l:=B.cs) (d:=B.dc) (z:=c) (test:=Mesh.step) (f:=rad) step_spec hC (rad_mono hc) he
  obtain ⟨x,h₁,e⟩ := exists_blend hr
  obtain ⟨y,h₂,f⟩ := exists_blend hz
  exact ⟨⟨B.polar,v,w⟩,⟨rfl,hv₀,hw₀,⟨sub_nonneg.mpr (hr.1.trans hr.2),hx⟩,
    ⟨sub_nonneg.mpr (hz.1.trans hz.2),hy⟩⟩,ep,x,y,h₁,h₂,e,f⟩

end Chart.Series

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box

theorem tilt_between {c t : ℝ} {u : Chart.Series.Cell} {S : Fixed.Series.Stride}
    (h : Place u c t) (ht : t ∈ Icc (0:ℝ) 1) (w : S.Holds u) :
    t ∈ Icc (rad u.tilt.1) (rad u.tilt.2) := by
  have hr (a : ℕ) (ha : a ≤ 1000000) : rad a ∈ Icc (-1:ℝ) 1 := by
    have q : (a:ℝ) ≤ 1000000 := by exact_mod_cast ha
    have l : (0:ℝ) ≤ a := Nat.cast_nonneg a
    unfold rad
    constructor <;> linarith only [l,q]
  obtain ⟨_,x,y,_,hy,_,ey⟩ := h
  have hl : Chart.Series.angle u.tilt.1 ≤ Real.arcsin t := by
    rw [← ey]
    exact (blend_repeat _ _).symm.le.trans (blend_mono hy le_rfl w.ht)
  have hu : Real.arcsin t ≤ Chart.Series.angle u.tilt.2 := by
    rw [← ey]
    exact (blend_mono hy w.ht le_rfl).trans (blend_repeat _ _).le
  have hx : t ∈ Icc (-1:ℝ) 1 := ⟨by linarith only [ht.1],ht.2⟩
  exact ⟨(Real.strictMonoOn_arcsin.le_iff_le (hr _ w.hu.1) hx).mp hl,
    (Real.strictMonoOn_arcsin.le_iff_le hx (hr _ w.hu.2)).mp hu⟩

end Chart.Latitude.Cover.Split
end
end N18.Interpolation.LabelLaw.Ball

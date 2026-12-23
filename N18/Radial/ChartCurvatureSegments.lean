import N18.Radial.ChartCurvatureRow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Mesh Real N18.Interpolation.LabelLaw.Ball.Offers

variable {B T : Ball.Data} {P Q : Profile} {d c y : ℝ}
    (hB : Box.Matches B P) (hT : Box.Matches T Q)
    (hd : d ≠ 0)

open Chord

theorem replace_row {f g : ℝ → ℝ} {u v K : ℝ} (h : Support f K u v)
    (he : ∀ x ∈ Icc u v, g x = f x) : Support g K u v := by
  intro x hx
  obtain ⟨a,b,k,e,s,t,m,n⟩ := h x hx
  have l := hx.1.trans hx.2
  exact ⟨a,b,k,(he x hx).trans e,s.trans_eq (he u (left_mem_Icc.mpr l)).symm,
    t.trans_eq (he v (right_mem_Icc.mpr l)).symm,m,n⟩

include hB hT hd

theorem bias_support (ps : List Patch) {E : Set Table} (hE : MeasurableSet E)
    (hy : 0 ≤ cos y) {u v K : ℝ} (hu : -(1/2:ℝ) < u) (hv : v < 1/2)
    (hb : ∀ z ∈ Icc u v, bill (profiles B T) false d z y ≤ K) :
    Support (fun z => Middle.row Q d ps E P z y) K u v := by
  have c₀ : ∀ x ∈ Icc (-(1/2):ℝ) (1/2), |x| < 1 := by
    intro x hx
    rw [abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have i : Icc u v ⊆ Ioo (-(1/2):ℝ) (1/2) := fun _ hx =>
    ⟨hu.trans_le hx.1,hx.2.trans_lt hv⟩
  refine replace_row (along_series (profiles B T) false d Ioo_subset_Icc_self isOpen_Ioo
    c₀ continuous_id (continuous_const (y := y)) (fun x hx a =>
      track_c a d (c₀ x (Ioo_subset_Icc_self hx)) y) i hb hE
    (coupled 0 ps (slices E)-1) ((coupled 1 ps (slices E)-coupled 0 ps (slices E))/d)) ?_
  intro x hx
  rw [row_eq hB hT hd false (c₀ _ (Ioo_subset_Icc_self (i hx))) hy hE]
  simp only [series,coupled,blend]
  ring

theorem angle_support (ps : List Patch) {E : Set Table} (hE : MeasurableSet E)
    (hc : |c| < 1) {u v L : ℝ} (hy : ∀ z ∈ Icc u v, 0 ≤ cos z)
    (hb : ∀ z ∈ Icc u v, bill (profiles B T) true d c z ≤ L) :
    Support (Middle.row Q d ps E P c) L u v := by
  have i : Icc u v ⊆ Ioo (u-1) (v+1) := fun _ hx =>
    ⟨(sub_one_lt _).trans_le hx.1,hx.2.trans_lt (lt_add_one _)⟩
  refine replace_row (along_series (profiles B T) true d Ioo_subset_Icc_self isOpen_Ioo
    (fun _ _ => hc) continuous_const continuous_id (fun x _ a => track_y a d hc x)
    i hb hE (coupled (c/d) ps (slices E)-1) 0) ?_
  intro x hx
  rw [row_eq hB hT hd true hc (hy x hx) hE,zero_mul,add_zero]
  rfl

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball

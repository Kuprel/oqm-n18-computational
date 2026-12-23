import N18.Radial.MeshProduct

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase

def massAt (a : ℝ) := min (sin a) (19/200) / ((19/200)*(381/400))

theorem weight_at (R : Frame) {a : ℝ} (ha : Hats.height R = sin a) :
    NorthSize.weight R = massAt a := by
  rw [NorthSize.weight_formula,ha,massAt]

theorem mass_error {a b t : ℝ} (h : Latitude a b)
    (hk : sin b ≤ 19/200 ∨ 19/200 ≤ sin a)
    (ht : t ∈ Icc (0:ℝ) 1) :
    massAt (blend t a b) - blend t (massAt a) (massAt b)
      ∈ Icc 0 (400/381*(b-a)^2/8) := by
  obtain ⟨u,v⟩ := h.sub (between h.ord ht)
  unfold massAt
  rcases hk with hk|hk
  · rw [min_eq_left (v.mono.trans hk),min_eq_left (h.mono.trans hk),min_eq_left hk]
    have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg (b-a))
    have hl := sin_lower h ht
    have hu := sin_upper h ht
    unfold blend at *
    constructor <;> field_simp <;> linarith only [hl,hu,hm]
  · rw [min_eq_right (hk.trans u.mono),min_eq_right hk,min_eq_right (hk.trans h.mono)]
    simp only [mem_Icc,blend]
    constructor <;> linarith only [sq_nonneg (b-a)]

def errorCharge (ε : ℝ) :=
  Offers.columnValue true true (fun _ => ε)

theorem error_total (ε : ℝ) :
    (∫ x, errorCharge ε x ∂tableLaw) = ε := by
  have h := Offers.column_integral true true
    (integrable_const (μ := uniform) ε) MeasurableSet.univ
  simpa [errorCharge] using h

theorem error_nn {ε : ℝ} (h : 0 ≤ ε) (x : Table) : 0 ≤ errorCharge ε x := by
  unfold errorCharge Offers.columnValue
  split <;> positivity

end Mesh
end
end N18.Interpolation.LabelLaw.Ball

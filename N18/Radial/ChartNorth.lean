import N18.Radial.ChartWeights

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

variable (L : Layout)

theorem narrow : ∀ i : Fin 13,
    z (i.val+1) ≤ 19/200 ∨ 19/200 ≤ z i.val := by decide +kernel

theorem height_range (i : Fin 13) {j : ℕ} (hj : j ≤ L.rows i) :
    sin (L.row i j) ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ) := by
  have a : Latitude (angle i.val) (L.row i j) :=
    ⟨(latitude i).lo,(L.row_range i hj).1,L.row_high i hj⟩
  have b : Latitude (L.row i j) (angle (i.val+1)) :=
    ⟨L.row_low i hj,(L.row_range i hj).2,(latitude i).hi⟩
  have h := breaks i
  have u : (0:ℝ) ≤ z i.val := by exact_mod_cast h.1
  have v : (z i.val:ℝ) ≤ z (i.val+1) := by exact_mod_cast h.2.1.le
  have w : (z (i.val+1):ℝ) ≤ 1 := by exact_mod_cast h.2.2
  have l := a.mono
  have r := b.mono
  rw [angle,sin_arcsin (by linarith) (v.trans w)] at l
  rw [angle,sin_arcsin (by linarith) w] at r
  exact ⟨l,r⟩

theorem north_knot (v : L.Cells) :
    sin (L.grid.tile v).b ≤ 19/200 ∨ 19/200 ≤ sin (L.grid.tile v).a := by
  rcases v with ⟨ab,⟨i,j⟩,k⟩
  rcases narrow i with h|h
  · have e := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at e
    exact .inl ((L.height_range i j.isLt).2.trans e)
  · have e := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at e
    exact .inr (e.trans (L.height_range i j.isLt.le).1)

def position (p : L.Sites) := L.row p.2.1.1 p.2.1.2.val

def phase (p : L.Sites) := L.col p.2.2.val

theorem position_eq (v : L.Cells) (a b : Bool) :
    L.position (L.location v a b) = chooseSide (L.grid.tile v).a (L.grid.tile v).b a := by
  cases a <;> rfl

theorem phase_eq (v : L.Cells) (a b : Bool) :
    L.phase (L.location v a b) = chooseSide (L.grid.tile v).d (L.grid.tile v).e b := by
  cases b <;> rfl

def payload (p : L.Sites) :=
  (if p.1 = (true,true) then massAt (L.position p) else 0) * L.weight p

def sizeError (δ : ℝ) : ℝ := 400/381*δ^2/8

theorem north {δ : ℝ} (h : ∀ i, L.dy i ≤ δ) :
    L.grid.North L.weight L.payload (sizeError δ) := by
  refine ⟨by unfold sizeError; positivity,fun v _ => L.north_knot v,?_,?_⟩
  · rintro ⟨ab,⟨i,j⟩,k⟩ _
    change 400/381*(L.row i (j.val+1) - L.row i j.val)^2/8 ≤ _
    rw [L.yGap]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (L.dy_pos i).le (h i) 2) (by norm_num)) (by norm_num)
  · intro v a b
    rw [Grid.sample,payload,mul_div_cancel_right₀ _ (L.weights.positive _).ne']
    change (if v.1 = (true,true) then massAt (L.position (L.location v a b)) else 0) = _
    rw [L.position_eq]
    rfl

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball

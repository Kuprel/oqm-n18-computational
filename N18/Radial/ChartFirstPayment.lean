import N18.Radial.ChartFirstAtom

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Pay Fixed Fast.Refine


variable {n : ℕ} {H : Axis → ℝ} {w : Fast.Weights} {y : ℝ}

theorem Step.push (B : Book n) {p : Fast.Piece n} (m : ℤ)
    (h : Encloses w H) (hp : p.see.good w.weight) (hy : y ∈ Icc 0 (mass w.weight)) :
    Step B (B.push w p m) (fun i => y * H i) (y * real m) := by
  intro V hv
  have u : y / mass w.weight ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hy.1 (mass_pos h.pos).le,(div_le_one (mass_pos h.pos)).mpr hy.2⟩
  have e (a : ℝ) : y / mass w.weight * (mass w.weight * a) = y*a := by
    rw [← mul_assoc,div_mul_cancel₀ _ (mass_pos h.pos).ne']
  have q := (placed_paid h hp B m V hv).portion (cost_nonneg _ _) u
  rw [due_push,convert_add,add_sub_cancel_left]
  simpa only [e] using q

theorem Step.corner (B : Book (n+1)) (P : Fast.Sheet (n+1)) (m : ℤ)
    (h : Encloses w H) (hy : y ∈ Icc 0 (mass w.weight)) :
    Step B (B.add P w m) (fun i => y * H i) (y * real m) := by
  rw [Book.add]
  exact Step.push B m h (by rw [Fast.choose_ok]; exact Batch.choose_ok _ _ h.pos.le) hy

theorem Step.two {B C D : Book n} {f : Bool → Axis → ℝ} {d : Bool → ℝ}
    (g : Step B C (f false) (d false)) (h : Step C D (f true) (d true)) :
    Step B D (fun i => ∑ j, f j i) (∑ j, d j) := by
  have e : (fun i => ∑ j, f j i) = f false + f true := by
    funext i
    rw [Fintype.sum_bool,Pi.add_apply,add_comm]
  rw [e,Fintype.sum_bool,add_comm (d true)]
  exact g.add h

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

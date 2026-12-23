import N18.Radial.ChartFirstAligned
import N18.Radial.ChartFirstBisect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Pay Fixed Fast.Refine


variable {n : ℕ}

theorem process_ok {Q : Quad} {P : Plane} {W : Spacing} {T : Mesh.Tile}
    (h : Aligned Q P) (hw : Fits W T) (g : Box.Pair)
    (extra : Bool) (V : Fast.Sheet (n+1)) (depth : ℕ) (B : Book (n+1)) :
    Settles T g P B (Quad.process extra V depth W Q B) := by
  induction depth generalizing B T P W Q with
  | zero => exact h.settle hw g Q.signs V B
  | succ depth ih =>
    rw [Quad.process]
    split
    · exact h.settle hw g Q.signs V B
    · next along e =>
      exact Settles.join T along g P
        (ih (h.branch along false) (hw.branch along false) _)
        (ih (h.branch along true) (hw.branch along true) _)

theorem Step.fold {k : ℕ} (f : Book n → Fin k → Book n) (B : Book n)
    (H : Fin k → Axis → ℝ) (d : Fin k → ℝ)
    (h : ∀ C i, Step C (f C i) (H i) (d i)) :
    Step B (Fin.foldl k f B) (∑ i, H i) (∑ i, d i) := by
  induction k generalizing B with
  | zero => simpa using Step.id B
  | succ k ih =>
    rw [Fin.foldl_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    exact (h B 0).add (ih _ _ (fun j => H j.succ) (fun j => d j.succ) (fun C j => h C _))

theorem Step.quad (f : Book n → Fast.Pair → Book n) (B : Book n)
    (H : Fast.Pair → Axis → ℝ) (d : Fast.Pair → ℝ)
    (h : ∀ C i, Step C (f C i) (H i) (d i)) :
    Step B (Fast.allFour f B) (∑ i, H i) (∑ i, d i) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fast.allFour]
  exact ((h B (true,true)).add (h _ (true,false))).add
    ((h _ (false,true)).add (h _ (false,false)))

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

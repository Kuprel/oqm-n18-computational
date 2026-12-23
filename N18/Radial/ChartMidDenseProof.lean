import N18.Radial.ChartMidDense
import N18.Radial.ChartMidFace

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


open N18.Interpolation.Shells.Moment

open N18.Interpolation.LabelLaw.Ball.Chart.Mid
namespace Mat
variable {n m k : ℕ}

@[simp] theorem read_save (A : Block n m) : read (save A) = A := by
  funext i j
  simp [read,save]

theorem lower_eq (A : Mat (n+1) (n+1)) :
    read (lower A) = Pivot.eliminate (read A) := by
  rw [lower,read_save,Pivot.eliminate,materialize_eq]

theorem positive_eq (A : Mat n n) : positive n A = Pivot.positive n (read A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [positive,Pivot.positive,ih,lower_eq]

theorem upper_eq (A : Mat (n+1) (n+1)) (b t : ℤ) :
    upper A b t = Pivot.upper (read A) b t := by
  rw [upper,positive_eq,read_save,Pivot.upper,materialize_eq]

theorem project_eq (P : Ledger n) (U : Block n (k+1)) :
    read (project P U) = P.project U := by
  simp only [project,Ledger.project,read_save,materialize_eq]

theorem board_eq (T : Block 8 (k+1)) : board T = Affine.ofRows T := by
  simp only [board,Affine.ofRows,read_save,materialize_eq]

theorem verify {P : Ledger n} {B : Block n (k+1)} {q : ℝ} {b t : ℤ}
    (h : (b:ℝ) ≤ q * Ledger.outerDen) (v : upper (project P B) b t) :
    ((Book.decode P).compose (shellReal B)).Ceiling q := by
  rw [upper_eq,project_eq] at v
  exact N18.Interpolation.LabelLaw.Ball.Chart.Mid.Book.ceiling h v

end Mat

end
end N18.Radial.MidCalc

import N18.Radial.ChartBatchDeposit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


variable {S : Type} {n : ℕ}

theorem finSum (step : S → Fin n → S) (start : S) (read : S → ℤ) (d : Fin n → ℤ)
    (h : ∀ u i, read (step u i) = read u + d i) :
    read (Fin.foldl n step start) = read start + ∑ i, d i := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ,Fin.sum_univ_succ,ih _ _ (fun i => d i.succ) (fun u i => h u _),h]
    rw [add_assoc]

def pairs (step : S → Box.Pair → S) (x : S) :=
  step (step (step (step x (true,true)) (true,false)) (false,true)) (false,false)

theorem pairSum (step : S → Box.Pair → S) (start : S) (read : S → ℤ) (d : Box.Pair → ℤ)
    (h : ∀ u i, read (step u i) = read u + d i) :
    read (pairs step start) = read start + ∑ i, d i := by
  simp only [pairs,h,Fintype.sum_prod_type,Fintype.sum_bool,add_assoc]

variable (L : Layout)

def walk (step : S → L.Sites → S) (start : S) :=
  Fin.foldl 13 (fun u i =>
    Fin.foldl (L.rows i+1) (fun v j =>
      Fin.foldl (L.cols+1) (fun w k =>
        pairs (fun z b => step z (b,⟨i,j⟩,k)) w) v) u) start

theorem walk_sum (step : S → L.Sites → S) (start : S) (read : S → ℤ) (d : L.Sites → ℤ)
    (h : ∀ u p, read (step u p) = read u + d p) :
    read (walk L step start) = read start + ∑ p, d p := by
  have e : (∑ p, d p) =
      ∑ i : Fin 13, ∑ j : Fin (L.rows i + 1), ∑ k : Fin (L.cols + 1),
        ∑ b : Box.Pair, d (b,⟨i,j⟩,k) := by
    rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [e,walk]
  apply finSum
  intro a i
  apply finSum
  intro b j
  apply finSum
  intro c k
  apply pairSum
  exact fun u p => h _ _

end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball

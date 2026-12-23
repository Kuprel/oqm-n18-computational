import N18.Radial.ChartMidShortGram
import N18.Radial.ChartMidTraceProof
import N18.Radial.ChartMidRasterProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast
noncomputable section


namespace Limb

variable {n : ℕ}

theorem sum_ok (a : Fin n → Int64) (b : Fin n → ℤ)
    (h : ∀ i, Stores (a i) (b i)) : Stores (sum a) (sumI b) := by
  unfold sum sumI
  induction n with
  | zero => exact zero_stores
  | succ n ih =>
    rw [Fin.foldl_succ_last,Fin.foldl_succ_last]
    exact (ih (fun i => a i.castSucc) (fun i => b i.castSucc)
      (fun i => h i.castSucc)).plus (h _)

theorem mean_ok (w : Cache n ℤ) (a : Fin n → Bool → Int64) (b : Fin n → Bool → ℤ)
    (h : ∀ i s, Stores (a i s) (b i s)) :
    Stores (mean (shrinkWeights w) a) (paired w.get b) := by
  refine sum_ok _ _ (fun i => ?_)
  simp only [shrinkWeights,cache_ok]
  exact (store _).times ((h i true).plus (h i false))

theorem gram_ok (p : Packed) (i j : Fin 9) :
    Stores (integrand (shrink p) i j) (gramEntry p i j) := by
  simp only [shrink,integrand,cache_ok,gramEntry]
  exact ((store _).times (store _)).times (store _)

theorem entry_ok (w : Cache n ℤ) (p : Grid n Packed) (i j : Fin 9) :
    resolve (average (shrinkWeights w) (shrinkGrid p) i j) (fun _ =>
      doubleMean w.get (fun k s l b => gramEntry (cell p k s l b) i j)) =
      doubleMean w.get (fun k s l b => gramEntry (cell p k s l b) i j) := by
  apply Stores.resolve
  refine mean_ok w _ _ (fun _ _ => mean_ok w _ _ (fun _ _ => ?_))
  rw [shrinkGrid,cell_eq]
  exact gram_ok _ _ _

theorem matrix_eq (w : Cache n ℤ) (p : Grid n Packed) :
    matrix w p = matrix9 w p := by
  rw [← symmetric9_eq]
  simp only [symmetric9,matrix,entry_ok]

theorem tables_eq (a b : Axis) (x y : Knots n Circle)
    (w : Cache n ℤ) (roles : Four Role) (p : Pair) :
    at4 (tables (prepare a) (prepare b) x y w roles) p =
      (at4 roles p).compute w (tabulate a b x y) := by
  simp only [tables,sampleGrid_eq,save4_ok,matrix_eq]
  rfl

end Limb

end
end N18.Radial.MidCalc

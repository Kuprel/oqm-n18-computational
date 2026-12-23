import N18.Radial.ChartMidDirect
import N18.Radial.ChartMidSwiftLoopProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Direct
open Limb (Stores store)

theorem vector_ok (p : Specimen) (i : Fin 9) :
    Stores ((vector p).get i) (p.get i) := by
  have h (a b : Int) : Stores (Swift.times (Limb.ofInt a) (Limb.ofInt b))
      (product a b) := by
    rw [Swift.times_ok]
    exact (store _).times (store _)
  fin_cases i
  · exact store p.demand
  · exact h (unit-p.f) unit
  · exact h (unit-p.f) p.p.first
  · exact h (unit-p.f) p.p.second
  · exact h (unit-p.f) p.p.fourth
  · exact h p.f unit
  · exact h p.f p.p.first
  · exact h p.f p.p.second
  · exact h p.f p.p.fourth

theorem gram_ok (r : Role) (p : SamplePoint) (i j : Fin 9) :
    Stores (Limb.integrand (sample r p) i j) (slow r p i j) := by
  simp only [sample,slow,Limb.integrand,gramEntry,Specimen.save,cache_ok]
  exact ((vector_ok _ _).times (vector_ok _ _)).times (store _)

variable {n : Nat}

theorem entry_ok (w : Cache n Int) (g : Grid n SamplePoint) (r : Role) (i j : Fin 9) :
    Limb.resolve (Swift.average (Limb.shrinkWeights w) (table r g) i j)
      (fun _ => doubleMean w.get (fun k s l b => slow r (cell g k s l b) i j)) =
    doubleMean w.get (fun k s l b => gramEntry (cell (r.pack g) k s l b) i j) := by
  have q : Swift.average (Limb.shrinkWeights w) (table r g) i j =
      Limb.average (Limb.shrinkWeights w) (table r g) i j := by
    simp only [Swift.average,Limb.average,Swift.mean,Limb.mean,Swift.sum,Limb.sum,
      Swift.integrand,Limb.integrand,Swift.times_ok,Swift.plus_ok]
  rw [q]
  simp only [Role.pack,cell_eq]
  apply Stores.resolve
  refine Limb.mean_ok w _ _ (fun _ _ => Limb.mean_ok w _ _ (fun _ _ => ?_))
  rw [table,cell_eq]
  exact gram_ok _ _ _ _

theorem matrix_eq (w : Cache n Int) (g : Grid n SamplePoint) (r : Role) :
    matrix w g r = Limb.matrix w (r.pack g) := by
  rw [Limb.matrix_eq,← symmetric9_eq]
  simp only [matrix,symmetric9,entry_ok]

theorem tables_eq (a b : Limb.Prepared) (x y : Knots n Circle)
    (w : Cache n Int) (roles : Four Role) : tables a b x y w roles =
      Limb.tables a b x y w roles := by
  simp only [tables,Limb.tables,Swift.sample_eq,matrix_eq]

end Direct

end N18.Radial.MidCalc

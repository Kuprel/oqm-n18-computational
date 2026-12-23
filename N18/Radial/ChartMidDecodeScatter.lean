import N18.Radial.ChartMidCollect
import N18.Radial.ChartMidScatter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Book

variable {n k : ℕ}

theorem collapse_entry (e : Fin n → Fin k) (p : Fin k) (f : Fin n → ℤ) :
    entry (Ledger.collapse e p f) =
      ∑ i, (if e i = p then (1:ℝ) else 0) * entry (f i) := by
  simp only [Ledger.collapse,sumI_eq,entry,Int.cast_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : e i = p <;> simp [h]

theorem scatter_kernel (e : Fin n → Fin k) (A : Ledger n) (p q : Fin k) :
    (Ledger.scatter e A).K p q =
      Ledger.collapse e p (fun i => Ledger.collapse e q (A.K i)) := by
  have u : (Fast.cache e).get = e := funext (Fast.cache_ok e)
  simp only [Ledger.scatter,Ledger.K,u,Fast.cache_ok]
  split
  · rw [Fast.cache_ok]
  · rename_i h
    push Not at h
    simp [Ledger.collapse,sumI_eq,h]

theorem scatter_vector (e : Fin n → Fin k) (A : Ledger n) (p : Fin k) :
    (Ledger.scatter e A).vec.get p = Ledger.collapse e p A.vec.get := by
  have u : (Fast.cache e).get = e := funext (Fast.cache_ok e)
  simp only [Ledger.scatter,u,Fast.cache_ok]

theorem scatter_eq (L : Strip) (A : Ledger 9) :
    decode (Ledger.scatter L.embed A) = (decode A).compose L.select := by
  simp only [decode,Quad.compose,Quad.mk.injEq]
  refine ⟨?_,?_,rfl⟩
  · funext p q
    simp only [scatter_kernel,collapse_entry,Finset.mul_sum,Shells.Moment.image,Strip.select]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · funext p
    rw [scatter_vector,collapse_entry]
    rfl

end Book

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartBranchAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


theorem Branch.diag {f : Point → ℝ} {K : Point} (hf : Branch f (diagonalBound K))
    (hk : ∀ i, 0 ≤ K i) :
    Diagonal f (K (false,false)) (K (false,true)) (K (true,false)) (K (true,true)) := by
  have h0 := Set.left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨⟨hk _,hk _,hk _,hk _⟩,?_,?_⟩
  · intro a ha b hb
    constructor
    · intro y hy
      have e : Box.axis (false,false) (make 0 y a b) = fun t => make t y a b := by
        funext t ⟨i,j⟩
        cases i <;> cases j <;> rfl
      simpa only [e] using hf.axis (false,false) (make_mem h0 hy ha hb)
    · intro i
      have e : Box.axis (false,true) (make (bit i) 0 a b) = fun t => make (bit i) t a b := by
        funext t ⟨k,j⟩
        cases k <;> cases j <;> rfl
      simpa only [e] using hf.axis (false,true) (make_mem (bit_mem i) h0 ha hb)
  · intro i j
    constructor
    · intro b hb
      have e : Box.axis (true,false) (make (bit i) (bit j) 0 b) =
          fun t => make (bit i) (bit j) t b := by
        funext t ⟨k,l⟩
        cases k <;> cases l <;> rfl
      simpa only [e] using hf.axis (true,false) (make_mem (bit_mem i) (bit_mem j) h0 hb)
    · intro k
      have e : Box.axis (true,true) (make (bit i) (bit j) (bit k) 0) =
          fun t => make (bit i) (bit j) (bit k) t := by
        funext t ⟨m,l⟩
        cases m <;> cases l <;> rfl
      simpa only [e] using hf.axis (true,true) (make_mem (bit_mem i) (bit_mem j) (bit_mem k) h0)

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartAllowances

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


def valid (U : Four → Hessian) := ∀ k i j, 0 ≤ U k i j

def vertical (U : Four → Hessian) (F : Jet) :=
  ∀ k, diagonalBound (fun i => U k i i) F

def bounded (U : Four → Hessian) (r : Four → ℝ) (F : Jet) :=
  (∀ k, ∀ z ∈ cube Pair, enclosure (U k) (F.hess z)) ∧ ∀ k, rateBound (r k) F

variable {f : Point → ℝ} {U : Four → Hessian} {r m : Four → ℝ}

theorem valid.common_nn (h : valid U) (i j : Pair) : 0 ≤ common U i j :=
  le_common U (fun k => h k i j)

theorem Branch.vertical_diag (hf : Branch f (vertical U)) (hn : valid U) :
    Diagonal f (common U (false,false) (false,false)) (common U (false,true) (false,true))
      (common U (true,false) (true,false)) (common U (true,true) (true,true)) := by
  apply Branch.diag (K := fun i => common U i i) _ (fun i => hn.common_nn i i)
  apply hf.mono
  intro F h z hz i
  exact neg_le.mp (le_common U fun k => neg_le.mp (h k z hz i))

theorem Branch.upper (hf : Branch f (vertical U)) (hn : valid U)
    (hm : ∀ k, f (vertex k) + small (U k) ≤ m k) : Upper f m := by
  refine ⟨_,_,_,_,hf.vertical_diag hn,?_⟩
  intro k
  rw [← small_unfold]
  exact (add_le_add_right (small_mono (common_le U k)) _).trans (hm k)

theorem Branch.bent (hf : Branch (-f) (bounded U r)) : Bent (charge (common U)) f := by
  intro x hx y hy
  exact hf.support hx hy (fun F h z hz =>
    (enclosure_common U (fun k => h.1 k z hz)).quad x y)

theorem Branch.room (hf : Branch (-f) (bounded U r)) (k j : Four) :
    f (vertex k)-r k ≤ f (vertex j) := by
  have b := (hf.mono (Q := rateBound (r k)) (fun F h => h.2 k)).range
    (vertex_mem k) (vertex_mem j)
  simp only [Pi.neg_apply] at b
  linarith only [b]

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

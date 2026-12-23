import N18.Radial.ChartNorthPaid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First


open Fixed

def hull (A B : ArrayK) : ArrayK := fun i j => max (A i j) (B i j)

variable {l u r c : ℝ} {A B : ArrayK} {ps : List Offers.Patch}

theorem hull_ok (h : Pay.Matrix A l ps) (k : Pay.Matrix B u ps) (hr : r ∈ Icc l u) :
    Pay.Matrix (hull A B) r ps := by
  refine ⟨h.valid,fun i j => (h.pos i j).trans (le_max_left _ _),?_⟩
  intro i j
  let g := (Bank.both 1 ps i j - Bank.both 0 ps i j)
  have d (s t : ℝ) : Bank.both s ps i j - Bank.both t ps i j = (s-t)*g := by
    simp only [g,Bank.both,Bank.rule,blend]
    ring
  rcases le_total g 0 with hg|hg
  · have a : Bank.both r ps i j ≤ Bank.both l ps i j := by
      rw [← sub_nonpos, d]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.1) hg
    exact (a.trans (h.covers i j)).trans (real_le (le_max_left _ _))
  · have a : Bank.both r ps i j ≤ Bank.both u ps i j := by
      rw [← sub_nonpos, d]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hg
    exact (a.trans (k.covers i j)).trans (real_le (le_max_right _ _))

def outerRates (i j : ℕ) := hull (Pay.outer i) (Pay.outer j)
def innerRates (i j : ℕ) := hull (Pay.inner i) (Pay.inner j)

theorem outerRates_ok {i j : ℕ} (hc : c ∈ Icc (rad i) (rad j)) :
    Pay.Matrix (outerRates i j) (c/(7/100)) Offers.outerPairs :=
  hull_ok (has_outer i) (has_outer j)
    ⟨div_le_div_of_nonneg_right hc.1 (by norm_num),div_le_div_of_nonneg_right hc.2 (by norm_num)⟩

theorem innerRates_ok {i j : ℕ} (hc : c ∈ Icc (rad i) (rad j)) :
    Pay.Matrix (innerRates i j) (c/(3/50)) Offers.highPairs :=
  hull_ok (has_inner i) (has_inner j)
    ⟨div_le_div_of_nonneg_right hc.1 (by norm_num),div_le_div_of_nonneg_right hc.2 (by norm_num)⟩

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball

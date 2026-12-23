import N18.Radial.ChartSteps

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Circle
open Real Mesh

variable {a b : ℝ} {n : ℕ}

theorem start (a b : ℝ) (n : ℕ) : atPart a b n 0 = a := by
  simp [atPart,blend]

theorem stop (a b : ℝ) (hn : 0 < n) : atPart a b n n = b := by
  simp [atPart,blend,div_self (show (n:ℝ) ≠ 0 by positivity)]

theorem increment (a b : ℝ) (n j : ℕ) :
    atPart a b n (j+1) - atPart a b n j = (b-a)/n := by
  unfold atPart blend
  push_cast
  ring

theorem increasing (hab : a < b) (hn : 0 < n) (j : ℕ) :
    atPart a b n j < atPart a b n (j+1) := by
  rw [← sub_pos,increment]
  exact div_pos (sub_pos.mpr hab) (by positivity)

theorem within (hab : a < b) (hn : 0 < n) {j : ℕ} (hj : j ≤ n) :
    atPart a b n j ∈ Icc a b := by
  have h : ∀ i : Fin n, atPart a b n i.val ≤ atPart a b n (i.val+1) :=
    fun i => (increasing hab hn i.val).le
  exact ⟨(start a b n).ge.trans (chain_le h (Nat.zero_le _) hj),
    (chain_le h hj le_rfl).trans (stop a b hn).le⟩

theorem segment (hab : a < b) (hn : 0 < n) {x : ℝ} (hx : x ∈ Ioc a b) :
    ∃! j : Fin n, x ∈ Ioc (atPart a b n j.val) (atPart a b n (j.val+1)) := by
  apply unique_chain (fun i => (increasing hab hn i.val).le)
  rwa [start,stop _ _ hn]

def meridians (n : ℕ) (hn : 0 < n) : Mesh.Axis n π where
  x := atPart 0 π n
  start := start _ _ _
  last := stop _ _ hn
  step i := increasing pi_pos hn i.val

end Chart.Fixed.Circle
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartMidSummaryProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

def leaf (w : Site) (L : Strip) (E : Edges) (k : Choice) (lo hi : ℤ) : Summary :=
  ⟨E.formula.2.run w E L k,lo,hi⟩

theorem leaf_ok {w : Site} {P : Pane} {E : Edges} {L : Strip} {k : Choice} {lo hi : ℤ}
    (hw : w.Valid) (ht : w.Tables) (p : P.Good) (h : E.Matches P 13) (f : E.fits 16)
    (b : ∀ R ∈ P.region, L.observe k w R 0 ∈ Icc (real lo) (real hi)) (n : ℕ) :
    Accurate w L P (leaf w L E k lo hi) n := by
  obtain ⟨hn,j⟩ := Edges.ready h f
  have z := CellData.leaf (Rule.local_ok hw ht h p hn j L k) b
  have ht := tick_pos
  refine z.relax le_rfl le_rfl p.area (by unfold tolerance baseError; positivity) ?_
  intro i r
  change P.area*baseError + |P.area * matrixReal (E.formula.2.run w E L k) i r -
      P.area * matrixReal (E.formula.2.run w E L k) i r| ≤ P.area*tolerance n
  rw [sub_self,abs_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) ht.le)) p.area.le

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

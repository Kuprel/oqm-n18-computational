import N18.Radial.ChartMidCone

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


variable {k : ℕ} {u : V k} {T : Rect 8 (k+1)} {P : Pane} {L : Strip} {w : Site}
    {s C δ N M A ε lo hi a d : ℝ} {G : Rect 9 9}
    {dual flip : Bool} {B : Rect 88 (k+1)}

/-- Two support estimates shared by all cells with these adjacent knots. -/
def RowBounds (T : Rect 8 (k+1)) (N M : ℝ) :=
  ∃ n : V 8, (∀ j, Ranged (T j) (n j)) ∧ (∑ j, n j) ≤ N ∧
    ∀ i, (∑ j : Fin 4, n (index8 (i,j)) * (frequency j:ℝ)^2) ≤ M

theorem RowBounds.eval (h : RowBounds T N M) (hu : normSq u ≤ 1) :
    l1 (act T (head 1 u)) ≤ N ∧ ∀ i, bend (act T (head 1 u)) i ≤ M := by
  obtain ⟨n,h,e,b⟩ := h
  refine ⟨(sum_le_sum fun i _ => (h i).eval hu).trans e,fun i => ?_⟩
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ((h _).eval hu)
    (sq_nonneg _)).trans (b i)

def Pane.Checked (P : Pane) (L : Strip) (T : Rect 8 (k+1)) (s δ C : ℝ) :=
  Tested T s δ C (P.start L) P.c ∧ Tested T s δ C (P.start L) P.d ∧
  Tested T s δ C (P.stop L) P.c ∧ Tested T s δ C (P.stop L) P.d

theorem Pane.Checked.eval (h : P.Checked L T s δ C) (hs : |s| = 1) (he : 0 ≤ δ)
    (hu : normSq u ≤ 1) (hl : l1 (act T (head 1 u)) ≤ N) :
    P.AtCorners L s (act T (head 1 u)) (C + δ*N) :=
  ⟨h.1.eval hs he hu hl,h.2.1.eval hs he hu hl,h.2.2.1.eval hs he hu hl,
    h.2.2.2.eval hs he hu hl⟩

theorem CellData.corner_prices (h : CellData w L P.region G A ε lo hi)
    (hw : w.Valid) (hs : P.within L)
    (r : RowBounds (L.affine dual B) N M) (hδ : 0 ≤ δ)
    (hc : P.Checked L (L.affine dual B) (Envelope.dir flip) δ C)
    (hd : 0 < d) (hn : 0 ≤ a)
    (ha : A * Envelope.factor d (P.top (C+δ*N) M lo hi flip) ≤ a) :
    Prices w (points dual B) L.straight L.positive P.region
      (cellQuad L G ε A (1+N) a d flip) := by
  refine h.prices hw P.measurable hs.support hd hn ha ?_ ?_
  · intro p hz hp
    obtain ⟨u,hu,e⟩ := L.locate hz
    rw [L.local_l1 p hp,e]
    exact add_le_add le_rfl (r.eval hu).1
  · intro p hz hp
    obtain ⟨u,hu,e⟩ := L.locate hz
    obtain ⟨x,y⟩ := r.eval hu
    refine Pane.intercept hs (show L.restrictVec p 0 = -1 from hp) ?_ ?_
    · rw [e]; exact y
    · rw [e]
      exact hc.eval (by cases flip <;> norm_num [Envelope.dir]) hδ hu x

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

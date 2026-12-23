import N18.Radial.ChartMidPayment
import N18.Radial.ChartMidMerge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


/-- Data shared by all radii on one cell. The lower support may change
between leaves even when the Gram matrix is aggregated over a parent. -/
def CellData (w : Site) (L : Strip) (E : Set Frame) (G : Rect 9 9) (A ε lo hi : ℝ) :=
  ∃ f : Frame → V 9, Moment.Local (uniform.restrict E) f G unity A ε ∧
    ∀ R ∈ E, (∃ k, f R = L.observe k w R) ∧ f R 0 ∈ Icc lo hi

namespace CellData
variable {w : Site} {L : Strip} {E F : Set Frame} {G H J : Rect 9 9}
    {A B C ε δ η lo hi lo' hi' : ℝ}

theorem leaf {k : Choice} (h : Moment.Local (uniform.restrict E) (L.observe k w)
    G unity A ε) (b : ∀ R ∈ E, L.observe k w R 0 ∈ Icc lo hi) :
    CellData w L E G A ε lo hi :=
  ⟨_,h,fun R hr => ⟨⟨k,rfl⟩,b R hr⟩⟩

theorem relax (h : CellData w L E G A ε lo hi) (hl : lo' ≤ lo) (hu : hi ≤ hi')
    (hb : 0 < B) (hd : 0 ≤ δ) (e : ∀ i j, A*ε + |A*G i j - B*H i j| ≤ B*δ) :
    CellData w L E H B δ lo' hi' := by
  obtain ⟨f,h,b⟩ := h
  refine ⟨f,h.changeGram hb hd e,fun R hr => ?_⟩
  exact ⟨(b R hr).1,Icc_subset_Icc hl hu (b R hr).2⟩

theorem join (h : CellData w L E G A ε lo hi) (k : CellData w L F H B δ lo' hi')
    (he : MeasurableSet E) (hf : MeasurableSet F) (hd : Disjoint E F)
    (hc : 0 < C) (hη : 0 ≤ η)
    (e : ∀ i j, (A*ε + B*δ) + |A*G i j + B*H i j - C*J i j| ≤ C*η) :
    CellData w L (E ∪ F) J C η (min lo lo') (max hi hi') := by
  classical
  obtain ⟨f,p,a⟩ := h
  obtain ⟨g,q,b⟩ := k
  let u := E.piecewise f g
  have ep (R : Frame) (hr : R ∈ E) : f R = u R := by simp [u,hr]
  have eq (R : Frame) (hr : R ∈ F) : g R = u R := by
    have ht : R ∉ E := fun r => Set.disjoint_left.mp hd r hr
    simp [u,ht]
  refine ⟨u,(p.congr (ae_restrict_of_forall_mem he ep)).merge
    (q.congr (ae_restrict_of_forall_mem hf eq)) hd hf hc hη e,fun R hr => ?_⟩
  rcases hr with hr|hr
  · rw [← ep R hr]
    exact ⟨(a R hr).1,Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (a R hr).2⟩
  · rw [← eq R hr]
    exact ⟨(b R hr).1,Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (b R hr).2⟩

end CellData

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

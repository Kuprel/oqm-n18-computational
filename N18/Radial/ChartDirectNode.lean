import N18.Radial.ChartDirectMargin

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Middle
open Real Chord Mesh Ranked N18.Interpolation.LabelLaw.Ball.Offers


variable {K I : Type} [Fintype K] [Fintype I] [DecidableEq K]
    {G : Grid I K} {W w m : K → ℝ} {l ε d c δ η : ℝ} {S : List Node}
    {H : K → Slices} {ps : List Patch} {X Y : Profile} {t : ℕ}

theorem row_eq (ht : t ≤ 1000000) (A : Set Table) :
    row Y d ps A X c (angle t) =
      deficit ps (c/d) (atTilt X Y d c (rad t)) A := by
  have n : (t:ℝ) ≤ 1000000 := by exact_mod_cast ht
  have hs : sin (angle t) = rad t := by
    apply sin_arcsin <;> linarith [Nat.cast_nonneg (α:=ℝ) t]
  rw [row,hs]
  rfl

theorem Direct.node (h : Direct H w (l-ε) δ (c/d) ps m η)
    (C : Grid.Data G W w ε S H ps)
    (hd : 0 < d) (hu : d < 1) (hc : c ∈ Icc 0 d) (ht : t ≤ 1000000)
    (hp : ps.all Patch.check = true) (hm : Compare G W m (atTilt X Y d c (rad t)) (· ≤ ·))
    {A : Set Table} (ha : MeasurableSet A)
    (hs : NorthSize.q (northTag ⁻¹' A) ∈ Icc l δ) : row Y d ps A X c (angle t) ≤ -η := by
  have u : rad t ∈ Icc (0:ℝ) 1 := by
    constructor
    · unfold rad; positivity
    · have n : (t:ℝ) ≤ 1000000 := by exact_mod_cast ht
      unfold rad; linarith
  have b := normalization X Y hd hu hc u
  rw [row_eq ht]
  exact h.deficit_le C ha (by rwa [sub_add_cancel])
    ⟨div_nonneg hc.1 hd.le,(div_le_one hd).mpr hc.2⟩ hp b.1 b.2 hm

end Chart.Middle
end
end N18.Interpolation.LabelLaw.Ball

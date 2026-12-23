import N18.Radial.ChartMiddle

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Middle
open Real Records N18.Interpolation.LabelLaw.Ball.Offers

def row (T : Profile) (d : ℝ) (ps : List Patch) (A : Set Table) (S : Profile) (c θ : ℝ) :=
  deficit ps (c/d) (fun s b α φ => density S.shape T.shape s b d (c/d) c (sin θ) α φ) A

def regular := makeProfile low_transforms low_fields
def polar := makeProfile polar_transforms polar_fields

abbrev Check := (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop

def Data (test : Check) (T : Profile) (d : ℝ) (ps : List Patch) :=
  ∀ A, MeasurableSet A → NorthSize.q (northTag ⁻¹' A) ∈ Icc (3/20) (9/10) →
    test (row T d ps A regular) (row T d ps A polar)

variable {c t d : ℝ} {ps : List Patch} {T : Profile} {E : Set Frame}
  {f : Table → ℝ} {test : Check}

theorem switch (T : Profile) (d : ℝ) (ps : List Patch) (A : Set Table)
    (c : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (if t < 99/100 then row T d ps A regular else row T d ps A polar) c (arcsin t) =
      deficit ps (c/d) (Chart.surface T d c t) A := by
  have e := sin_arcsin (show -1 ≤ t by linarith [ht.1]) ht.2
  have eq : Chart.surface T d c t = (fun s b α φ => density (initial t).shape T.shape s b d (c/d) c t α φ) := rfl
  split
  · next h => simp only [row,eq,initial,if_neg (not_le.mpr h),regular,e]
  · next h => simp only [row,eq,initial,if_pos (le_of_not_gt h),polar,e]

theorem Data.holds (h : Data test T d ps) (ht : t ∈ Icc (0:ℝ) 1)
    (M : Model ps (c/d) f (Chart.surface T d c t))
    (hb : ∀ {g k}, test g k → (if t < 99/100 then g else k) c (arcsin t) ≤ -1/200000)
    (hs : NorthSize.q E ∈ Icc (3/20) (9/10)) : meets (c/d) ps f E := by
  intro A ha he
  apply (M.deficit_le ha).mp
  rw [← switch _ _ _ _ _ ht]
  rw [← he] at hs
  exact (hb (h A ha hs)).trans (by norm_num)

end Chart.Middle
end
end N18.Interpolation.LabelLaw.Ball

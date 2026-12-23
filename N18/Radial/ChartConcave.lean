import N18.Radial.ChartBox

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Mesh Finset

variable {I J : Type} [Fintype I] [Fintype J] {D : I → ℝ} {f : (I → ℝ) → ℝ}

def Bent (D : I → ℝ) (f : (I → ℝ) → ℝ) :=
  ∀ x ∈ cube I, ∀ y ∈ cube I, Chord.Support (fun t => -f (line x y t)) (cost D x y) 0 1

theorem along (hf : Bent D f) {x y : I → ℝ} (hx : x ∈ cube I) (hy : y ∈ cube I)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    blend t (f x) (f y) ≤ f (line x y t) + cost D x y/2*t*(1-t) := by
  have h := sharp (hf x hx y hy) ht
  rw [line_left,line_right] at h
  unfold blend at *
  linarith only [h]

theorem concavity (hf : Bent D f) (v : I → ℝ) :
    ConcaveOn ℝ (cube I) (fun x => f x - cost D v x / 2) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have e : a = 1-b := by linarith only [hab]
  subst a
  have ht : b ∈ Icc (0:ℝ) 1 := ⟨hb,sub_nonneg.mp ha⟩
  change (1-b) * (f x - _) + b * (f y - _) ≤ f (line x y b) - cost D v (line x y b) / 2
  rw [cost_line]
  have h := along hf hx hy ht
  unfold blend at *
  linarith only [h]

theorem minorant (hd : ∀ i, 0 ≤ D i) (hf : Bent D f) :
    Clipped.Minorants (cube I) f ((∑ i, D i) / 2) := by
  intro v hv
  refine ⟨_,concavity hf v,?_,?_⟩
  · simp [cost]
  intro x hx
  obtain ⟨ha,hb⟩ := cost_bounds hd hv hx
  exact ⟨by linarith only [hb],by linarith only [ha]⟩

theorem floor (P : Mix J) {v : J → I → ℝ} (hv : ∀ j, v j ∈ cube I)
    {m : J → ℝ} {δ : ℝ} (hδ : ∀ x ∈ cube I, δ ≤ f x)
    (hd : ∀ i, 0 ≤ D i) (hf : Bent D f)
    (hm : ∀ j, m j ≤ max δ (f (v j) - (∑ i, D i) / 2)) :
    P.value m ≤ f (P.merge v) := by
  have h := Clipped.interpolate (t:=Finset.univ) (convex_Icc _ _) hδ
    (minorant hd hf) (fun j _ => P.positive j) P.unit (fun j _ => hv j)
  rw [P.sum_smul] at h
  exact (P.mono hm).trans h

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

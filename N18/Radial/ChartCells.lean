import N18.Radial.ChartLocation

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Series
open Mesh Real Records

def Cell.starting (u : Cell) : Profile :=
  if u.pole then makeProfile polar_transforms polar_fields
  else makeProfile low_transforms low_fields

def Cell.panel (u : Cell) (T : Profile) (d : ℝ) : Chart.Panel where
  lo := rad u.bias.1 / d
  hi := rad u.bias.2 / d
  surface x y s b α φ := Chart.density u.starting.shape T.shape s b d (u.C x / d)
    (u.C x) (sin (u.θ y)) α φ

theorem Cell.ratio (u : Cell) (T : Profile) (d x : ℝ) :
    (u.panel T d).ratio x = u.C x/d := by
  simp only [panel,Chart.Panel.ratio,C,blend]
  ring

theorem initial_eq {u : Cell} {t : ℝ} (h : u.pole = true ↔ 99/100 ≤ t) :
    u.starting = initial t := by
  simp only [Cell.starting,initial,h]

theorem Place.applies {u : Cell} {c t : ℝ} (hi : Place u c t)
    (ht : t ∈ Icc (0:ℝ) 1) (T : Profile) (d : ℝ) :
    ∃ x y, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧
      (u.panel T d).ratio x = c/d ∧ (u.panel T d).surface x y = Chart.surface T d c t := by
  obtain ⟨h,x,y,hx,hy,e,f⟩ := hi
  refine ⟨x,y,hx,hy,?_,?_⟩
  · rw [Cell.ratio,e]
  · funext s b α φ
    simp only [Cell.panel,Chart.surface,e,f,initial_eq h,sin_arcsin (by linarith [ht.1]) ht.2]

def Through (P : Plan) (test : Block → Cell → Prop) :=
  ∀ B ∈ P.leaves, B.valid = true → ∀ u, Range u B → test B u

theorem Through.apply {P : Plan} {test : Block → Cell → Prop} {lo hi : ℕ}
    (h : Through P test) (hg : P.valid 0 1000000 lo hi = true)
    {t c : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (rad lo) (rad hi)) :
    ∃ B u, Place u c t ∧ test B u := by
  obtain ⟨B,hb,hv,ho⟩ := Plan.select hg (show t ∈ Icc (rad 0) (rad 1000000) by
    norm_num [rad]; exact ht) hc (.inr rfl)
  obtain ⟨u,hu,he⟩ := Block.place hv ho
  exact ⟨B,u,he,h B hb hv u hu⟩

end Chart.Series
end
end N18.Interpolation.LabelLaw.Ball

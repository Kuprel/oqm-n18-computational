import N18.Radial.ChartDeficit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Series
open Mesh Real N18.Interpolation.LabelLaw.Ball.Offers

def Margins (P : Plan) (T : Profile) (d : ℝ) (ps : List Patch) (l u : ℝ) :=
  Through P fun _ v => (v.panel T d).Margins ps l u

variable {P : Plan} {T : Profile} {ps : List Patch} {d c t l u : ℝ} {a b : ℕ}
    (hg : P.valid 0 1000000 a b = true)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (rad a) (rad b))
    {f : Table → ℝ} (M : Model ps (c/d) f (Chart.surface T d c t))

include hg ht hc M

theorem Margins.holds (h : Margins P T d ps l u) {E : Set Frame}
    (hq : NorthSize.q E ∈ Icc l u) : meets (c/d) ps f E := by
  intro A ha he
  apply (M.deficit_le ha).mp
  obtain ⟨_,v,hv,z⟩ := Through.apply h hg ht hc
  obtain ⟨x,y,hx,hy,hr,hf⟩ := hv.applies ht T d
  rw [← hr,← hf]
  rw [← he] at hq
  exact z.bound hx hy ha hq

theorem Tops.holds (h : Tops P T d ps l u) {E : Set Frame}
    (hq : NorthSize.q E ∈ Icc l u) : meets (c/d) ps f E :=
  M.upper (h.at_point hg ht hc) hq

theorem Bottoms.holds (h : Bottoms P T d ps u) {E : Set Frame}
    (hq : 1-u ≤ NorthSize.q E) : meets (c/d) ps f E :=
  M.lower (h.at_point hg ht hc) hq

end Chart.Series
end
end N18.Interpolation.LabelLaw.Ball

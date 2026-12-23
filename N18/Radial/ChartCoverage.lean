import N18.Radial.ChartCells
import N18.Radial.ChartData

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Series
open Mesh Real N18.Interpolation.LabelLaw.Ball.Offers

def Tops (P : Plan) (T : Profile) (d : ℝ) (ps : List Patch) (l δ : ℝ) :=
  Through P fun _ u => (u.panel T d).UpperTest ps l δ

def Bottoms (P : Plan) (T : Profile) (d : ℝ) (ps : List Patch) (δ : ℝ) :=
  Through P fun _ u => (u.panel T d).LowerTest ps δ

variable {P : Plan} {T : Profile} {ps : List Patch} {d c t l δ : ℝ} {a b : ℕ}
    (hg : P.valid 0 1000000 a b = true)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (rad a) (rad b))

include hg ht hc

theorem Tops.at_point (h : Tops P T d ps l δ) :
    UpperAt ps (c/d) (Chart.surface T d c t) l δ := by
  obtain ⟨_,u,hi,v⟩ := Through.apply h hg ht hc
  obtain ⟨x,y,hx,hy,hr,hf⟩ := hi.applies ht T d
  exact ⟨u.panel T d,x,y,hx,hy,hr,hf,v⟩

theorem Bottoms.at_point (h : Bottoms P T d ps δ) :
    LowerAt ps (c/d) (Chart.surface T d c t) δ := by
  obtain ⟨_,u,hi,v⟩ := Through.apply h hg ht hc
  obtain ⟨x,y,hx,hy,hr,hf⟩ := hi.applies ht T d
  exact ⟨u.panel T d,x,y,hx,hy,hr,hf,v⟩

end Chart.Series
end
end N18.Interpolation.LabelLaw.Ball

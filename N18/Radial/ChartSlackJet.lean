import N18.Radial.ChartIncJet

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


open Bank Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers


theorem Branch.replace {f g : Point → ℝ} {P : Jet → Prop} (h : Branch f P)
    (e : ∀ x ∈ cube Pair, g x = f x) : Branch g P := by
  intro x hx
  obtain ⟨F,a,b,c,d⟩ := h x hx
  exact ⟨F,a,(e x hx).trans b,fun y hy => (c y hy).trans_eq (e y hy).symm,d⟩

namespace Patchwork

variable (L : Layout) (u : Series.Cell) (v : L.Cells) (q : Ball.Data)
    (d : ℝ) (ps : List Patch)

def F := (zone L.grid u v).signed q d v.1.1 v.1.2
def I := (zone L.grid u v).incidence d ps v.1.1 v.1.2 v.2.1.1

theorem height {x : Point} (hx : x ∈ cube Pair) :
    sin ((zone L.grid u v).α.val x) ∈
      Icc (Lattice.z v.2.1.1.val:ℝ) (Lattice.z (v.2.1.1.val+1):ℝ) := by
  let p := L.grid.tile v
  have h : (zone L.grid u v).α.val x ∈ Icc p.a p.b := by
    rw [Zone.α,Jet.affine_val]
    exact Mesh.between p.vert.le ⟨hx.1 _,hx.2 _⟩
  have a := p.lat.sub h
  exact ⟨(L.height_range v.2.1.1 v.2.1.2.isLt.le).1.trans a.1.mono,
    a.2.mono.trans (L.height_range v.2.1.1 v.2.1.2.isLt).2⟩

theorem slack {P : Profile} (hq : Matches q P) (hd : d ≠ 0) (hp : ps.all matchPair = true)
    {x : Point} (hx : x ∈ cube Pair) :
    function L.grid ((u.panel P d).excess ps) v x =
      (I L u v d ps).val x - Jet.demand (F L u v q d) x := by
  have e := (zone L.grid u v).incidence_eq d ps v.1.1 v.1.2 v.2.1.1 hp (height L u v hx)
  rw [Zone.c_eq,Zone.α,Jet.affine_val] at e
  have a := surface_eq L.grid u v hq hd hx
  change incidenceField ((u.panel P d).ratio (x (false,false))) ps v.1.1 v.1.2
      (sin (blend (x (true,false)) (L.grid.tile v).a (L.grid.tile v).b)) -
    function L.grid (u.panel P d).surface v x = _
  rw [Series.Cell.ratio,a]
  exact congrArg (· - _) e

end Patchwork
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

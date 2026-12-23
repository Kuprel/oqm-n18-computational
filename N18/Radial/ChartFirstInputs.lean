import N18.Radial.ChartFirstBase
import N18.Radial.ChartFirstWalk

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Base

variable (L : Layout)

abbrev Data := Fast.Refine.Signed (Fast.numRows L) (Fast.numCols L)

def entry (X : Data L) (p : L.Sites) :=
  Fast.at4 (((X.get p.2.1.1).get p.2.1.2).get p.2.2) p.1

def read (X : Data L) (p : L.Sites) (b : Bool) := (entry L X p).get b

def vertical := Fast.cache (fun i => Fast.Word.encode (L.vertical i))

def prepare (X : Data L) (γ : ℕ) (extra : Bool) (depth : ℕ) : Test L.rows L.cols :=
  ⟨Fast.board L,X,vertical L,Fast.Word.encode (Pay.ratio γ),extra,depth⟩

variable (X : Data L) (γ : ℕ) (extra : Bool) (depth : ℕ)

theorem spacing_ok (v : L.Cells) :
    Fits ((prepare L X γ extra depth).spacing v) (L.grid.tile v) := by
  rcases v with ⟨g,⟨i,j⟩,k⟩
  simp only [prepare,Test.spacing,vertical,Fast.cache_ok,Layout.grid,Layout.panel]
  refine ⟨?_,by change (0:ℤ) < L.cols; exact_mod_cast L.cp,?_,?_⟩
  · rw [Fast.Word.encode_ok,L.yGap]
    exact L.vertical_ok i
  · rw [L.xGap,Int.cast_natCast]
    rfl
  · intro s
    simp only [Fast.save2_ok]
    erw [Fast.board_lat L i (endpoint j s)]
    simp only [Fast.assemble,Fast.latitude,TrigAt,Fast.Word.encode_ok]
    cases s
    · exact L.heights_ok i j.isLt.le
    · exact L.heights_ok i j.isLt

theorem spot_ok (v : L.Cells) (a b : Bool) :
    let s := ((prepare L X γ extra depth).quad v).corner a b
    let p := L.location v a b
    s.data.atom 0 = Batch.make L (fun _ => 0) p ∧
      s.signed = entry L X p ∧ s.fee = (Fast.Word.encode (Pay.ratio γ) |>.prod s.data.nominal).b := by
  rcases v with ⟨g,⟨i,j⟩,k⟩
  simp only [prepare,Test.quad,Quad.corner,Fast.save4_ok]
  refine ⟨?_,rfl,trivial⟩
  have he := congrArg (fun z : Fast.Site => z.w.atom 0)
    (Fast.board_site L i (endpoint j a) (endpoint k b) g)
  exact he.trans (Fast.weights_atom L i (endpoint j a) (endpoint k b) g (fun _ => 0))

end Base

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

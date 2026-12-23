import N18.Radial.ChartTinyAtlasProof
import N18.Radial.ChartTinyNativeLimit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole

namespace FastCheck
open Pole.Native

def guide (G : Guide) : TinyNative.Cap.Guide := ⟨G.low,G.high,G.discount⟩

def piece (J : Cell) : TinyNative.Cap.Slice := ⟨J.l,J.u⟩

def arc (Γ : Grid) (B : Ring) : TinyNative.Cap.Arc :=
  ⟨kind B.C,B.b,B.pos,(Γ B).map piece⟩

open Cap.FastCheck (mix_eq bound_eq)

theorem turn_eq (Γ : Grid) (B : Ring) :
    TinyNative.Cap.turn (arc Γ B) = Cell.flag B := by
  rcases B with ⟨C,b,q⟩
  cases C <;> rfl

variable (Γ : Grid) (B : Ring) (J : Cell)

theorem base_eq : (piece J).base (arc Γ B) = J.base B := by
  simp only [TinyNative.Cap.Slice.base,piece,arc,Cell.base,root_eq]
  rfl

theorem top_eq : (piece J).top (arc Γ B) = J.top B := by
  simp only [TinyNative.Cap.Slice.top,piece,arc,Cell.top,root_eq]
  rfl

theorem low_eq : TinyNative.Wing.low (piece J) (arc Γ B) = J.low B := by
  rw [TinyNative.Wing.low,base_eq]
  rfl

theorem high_eq : TinyNative.Wing.high (piece J) (arc Γ B) = J.high B := by
  rw [TinyNative.Wing.high,top_eq]
  rfl

theorem start_eq : TinyNative.Wing.start (piece J) (arc Γ B) = J.start B := by
  rw [TinyNative.Wing.start,base_eq]
  rfl

theorem finish_eq : TinyNative.Wing.finish (piece J) (arc Γ B) = J.finish B := by
  rw [TinyNative.Wing.finish,top_eq]
  rfl

theorem deep_eq : TinyNative.Wing.deep (piece J) (arc Γ B) = J.deep B := by
  rw [TinyNative.Wing.deep,base_eq]
  rfl

theorem light_eq : TinyNative.Wing.light (piece J) (arc Γ B) = J.light B := by
  rw [TinyNative.Wing.light,top_eq]
  rfl

theorem range_eq : (TinyNative.Wing.range (piece J) (arc Γ B)).interval = J.axialRange B := by
  rw [TinyNative.Wing.range,base_eq,turn_eq,Pole.Native.bitSign_eq,Cell.axialRange]
  split <;> exact bound_eq _ _

theorem amount_eq (G : Guide) (P Q : Slopes) :
    TinyNative.Wing.amount (piece J) (arc Γ B) (guide G) (encodeSlopes P) (encodeSlopes Q) =
      J.amount B G P Q := by
  simp only [TinyNative.Wing.amount,start_eq,finish_eq,low_eq,high_eq,turn_eq,
    show (arc Γ B).k = kind B.C by rfl,Fast.Word.a_ok,mix_eq,bound_eq,range_eq,
    Pole.Native.bitSign_eq,coefficient_eq]
  rfl

theorem scale_eq (u : ℚ) : TinyNative.Wing.scale u = scale u := rfl

def rawBlock (b : Block) : TinyNative.Wing.Block := ⟨tile b.e,b.peak⟩

theorem item_eq (G : Guide) (P Q : Slopes) :
    TinyNative.Wing.item (piece J) (arc Γ B) Pole.Native.table (guide G) (encodeSlopes P) (encodeSlopes Q) =
      rawBlock (J.block B G P Q) := by
  rw [TinyNative.Wing.item,deep_eq,light_eq,amount_eq,high_eq,low_eq,
    show (arc Γ B).k = kind B.C by rfl,straight_eq]
  simp only [rawBlock,tile,Cell.block,scale_eq,Pole.cache_eq,stash_eq]
  rfl

end FastCheck

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

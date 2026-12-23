import N18.Radial.ChartTinyRidgeClose
import N18.Radial.ChartTinyNativeRidge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (Cell Grid Block)
namespace FastCheck
open Pole.Native
open Wing.FastCheck (piece arc base_eq top_eq turn_eq rawBlock raw)
open Cap.FastCheck (mix_eq bound_eq)

def guide (G : Guide) : TinyNative.Ridge.Guide :=
  ⟨G.low,G.high,G.discount,G.floor,G.r⟩

variable (Γ : Grid) (B : Ring) (J : Cell)

theorem low_eq (r : ℚ) : TinyNative.Ridge.low (piece J) (arc Γ B) r = low J B r := by
  rw [TinyNative.Ridge.low,base_eq]
  rfl

theorem high_eq (r : ℚ) : TinyNative.Ridge.high (piece J) (arc Γ B) r = high J B r := by
  rw [TinyNative.Ridge.high,top_eq]
  rfl

theorem start_eq (r : ℚ) : TinyNative.Ridge.start (piece J) (arc Γ B) r = start J B r := by
  rw [TinyNative.Ridge.start,base_eq]
  rfl

theorem finish_eq (r : ℚ) : TinyNative.Ridge.finish (piece J) (arc Γ B) r = finish J B r := by
  rw [TinyNative.Ridge.finish,top_eq]
  rfl

theorem deep_eq (r : ℚ) : TinyNative.Ridge.deep (piece J) (arc Γ B) r = deep J B r := by
  rw [TinyNative.Ridge.deep,base_eq]
  rfl

theorem light_eq (r : ℚ) : TinyNative.Ridge.light (piece J) (arc Γ B) r = light J B r := by
  rw [TinyNative.Ridge.light,top_eq]
  rfl

theorem range_eq (r : ℚ) : (TinyNative.Ridge.axialRange (piece J) (arc Γ B) r).interval = axialRange J B r := by
  rw [TinyNative.Ridge.axialRange,base_eq,turn_eq,Pole.Native.bitSign_eq,axialRange]
  split <;> exact bound_eq _ _

theorem amount_eq (G : Guide) (P Q : Slopes) :
    TinyNative.Ridge.amount (piece J) (arc Γ B) (guide G) (encodeSlopes P) (encodeSlopes Q) =
      amount J B G P Q := by
  simp only [TinyNative.Ridge.amount,start_eq,finish_eq,low_eq,high_eq,turn_eq,
    show (arc Γ B).k = kind B.C by rfl,Fast.Word.a_ok,mix_eq,bound_eq,range_eq,
    Pole.Native.bitSign_eq,coefficient_eq]
  rfl

theorem scale_eq (r : ℚ) (u : ℚ) : TinyNative.Ridge.scale r u = scale r u := rfl

theorem charge_eq (G : Guide) (a y : ℚ) :
    TinyNative.Ridge.charge (piece J) (arc Γ B) (guide G) a y = charge B J G a y := by
  simp only [TinyNative.Ridge.charge,show (arc Γ B).k = kind B.C by rfl,straight_eq]
  rfl

theorem item_eq (G : Guide) (P Q : Slopes) :
    TinyNative.Ridge.item (piece J) (arc Γ B) Pole.Native.table (guide G) (encodeSlopes P) (encodeSlopes Q) =
      rawBlock (block J B G P Q) := by
  rw [TinyNative.Ridge.item,deep_eq,light_eq,amount_eq,high_eq,low_eq,charge_eq,charge_eq,
    show (arc Γ B).k = kind B.C by rfl,straight_eq]
  simp only [rawBlock,tile,block,scale_eq,Pole.cache_eq,stash_eq]
  rfl

theorem build_eq (G : Guide) (D : Ball.Data) (Γ : Grid) :
    TinyNative.Ridge.build Pole.Native.table (guide G) (book Records.polar) (book D)
      (Ring.all.map (arc Γ)) = Wing.FastCheck.raw (batches G D Γ) := by
  simp only [TinyNative.Ridge.build,Wing.FastCheck.raw,batches,List.map_map,Function.comp_def]
  refine List.map_congr_left ?_
  intro B _
  rw [show (arc Γ B).k = kind B.C by rfl,book_eq,book_eq,
    show (arc Γ B).cells = (Γ B).map piece by rfl]
  simp only [List.map_map,Function.comp_def,item_eq]

end FastCheck

end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyNativeTrack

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

def raw (bs : List Batch) : List (List TinyNative.Wing.Block) :=
  bs.map (fun b => b.2.map rawBlock)

theorem build_eq (G : Guide) (D : Ball.Data) (Γ : Grid) :
    TinyNative.Wing.build Pole.Native.table (guide G) (book Records.polar) (book D)
      (Ring.all.map (arc Γ)) = raw (batches G D Γ) := by
  simp only [TinyNative.Wing.build,raw,batches,List.map_map,Function.comp_def]
  refine List.map_congr_left ?_
  intro B _
  rw [show (arc Γ B).k = kind B.C by rfl,book_eq,book_eq,
    show (arc Γ B).cells = (Γ B).map piece by rfl]
  simp only [List.map_map,Function.comp_def,item_eq]

theorem flatten (bs : List Batch) : (raw bs).flatten = (bs.flatMap Prod.snd).map rawBlock := by
  induction bs with
  | nil => rfl
  | cons b bs h =>
    unfold raw at *
    rw [List.map_cons,List.flatten_cons,h,List.flatMap_cons,List.map_append]

theorem list_edges (es : List Block) :
    ((es.map rawBlock).map TinyNative.Wing.Block.e) = (es.map Block.e).map tile := by
  simp only [List.map_map,Function.comp_def,rawBlock]

theorem value_eq (v p : Vector) : TinyNative.Wing.value v p = value v p := by
  rw [TinyNative.Wing.value,Pole.Native.dot_eq]
  rfl

theorem drop_eq (p : Vector) (b : Block) :
    TinyNative.Wing.drop p (rawBlock b) = b.drop p := by
  rw [TinyNative.Wing.drop,value_eq]
  rfl

theorem filter_block (es : List Block) (p : Vector) :
    ((es.map rawBlock).filter fun b => !TinyNative.Wing.drop p b) =
      (es.filter fun b => !b.drop p).map rawBlock := by
  exact Pole.Native.filter_eq rawBlock (fun b => !TinyNative.Wing.drop p b) (fun b => !b.drop p)
    (fun b => congrArg Bool.not (drop_eq p b)) es

theorem trim_eq (p : Vector) (bs : List Batch) :
    TinyNative.Wing.trim p (raw bs) = raw (trim bs p) := by
  simp only [TinyNative.Wing.trim,raw,trim,List.map_map,Function.comp_def,filter_block]

theorem stock_eq (c : Vector) (bs : List Batch) :
    (TinyNative.Wing.stock c (raw bs)).val = stock c bs := by
  simp only [TinyNative.Wing.stock,flatten,list_edges,Pole.Native.cap_eq,stock,cap,
    stash_eq,Pole.cache_eq]

theorem sweep_eq (U : Cells) (c : Vector) (n : ℕ) (bs : List Batch) :
    TinyNative.Wing.sweep tariff U c n (raw bs) = raw (sweep U c n bs) := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [TinyNative.Wing.sweep,stock_eq,Pole.Native.ceiling_eq,trim_eq,sweep,ih]

end FastCheck

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

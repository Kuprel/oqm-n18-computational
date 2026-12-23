import N18.Radial.ChartTinyNativeTransfer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

namespace FastCheck
open Pole.Native

def raw (bs : List Batch) : List (List TinyNative.Tile) := bs.map (fun b => b.2.map tile)

theorem build_eq (G : Guide) (D : Ball.Data) (Γ : Grid) :
    TinyNative.Cap.build Pole.Native.table (guide G) (book Records.polar) (book D)
      (Ring.all.map (arc Γ)) = raw (batches G D Γ) := by
  simp only [TinyNative.Cap.build,raw,batches,List.map_map,Function.comp_def]
  refine List.map_congr_left ?_
  intro B _
  rw [show (arc Γ B).k = kind B.C by rfl,book_eq,book_eq,
    show (arc Γ B).cells = (Γ B).map piece by rfl]
  simp only [List.map_map,Function.comp_def,item_eq]

theorem cap_eq (bs : List Batch) :
    (TinyNative.cap (raw bs).flatten).val = cap bs := by
  have e : (raw bs).flatten = (bs.flatMap Prod.snd).map tile := by
    induction bs with
    | nil => rfl
    | cons b bs h =>
      unfold raw at *
      rw [List.map_cons,List.flatten_cons,h,List.flatMap_cons,List.map_append]
  rw [e,Pole.Native.cap_eq]
  rfl

theorem trim_eq (p : Vector) (bs : List Batch) :
    ((raw bs).map fun es => TinyNative.prune es p) = raw (trim bs p) := by
  simp only [raw,trim,List.map_map,Function.comp_def,Pole.Native.prune_eq]

theorem peel_eq (U : Cells) (n : ℕ) (bs : List Batch) :
    TinyNative.Cap.peel tariff U n (raw bs) = raw (peel U n bs) := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [TinyNative.Cap.peel,cap_eq,Pole.Native.ceiling_eq,trim_eq,peel,ih]

theorem total_eq (p : Vector) (bs : List Batch) :
    (TinyNative.Cap.total p (raw bs)).val = sumWeights p bs := by
  simp only [TinyNative.Cap.total,raw,TinyNative.Cap.lump,List.map_map,Function.comp_def,
    Pole.Native.weights_eq,sumWeights,lump,Pole.cache_eq,stash_eq]

theorem finish_all_eq (U : Cells) (p : Vector) (bs : List Batch) :
    TinyNative.Cap.finish U p (raw bs) = acceptable U p bs := by
  simp only [TinyNative.Cap.finish,total_eq,Pole.Native.prices_eq,acceptable]
  simp only [raw,List.all_map,Function.comp_def,Pole.Native.weights_eq,Pole.Native.verify_eq]

def evaluate (D : Ball.Data) (ps : List Patch) (l u : ℚ) (J : Job) :=
  full J.Γ && TinyNative.Cap.check Pole.Native.table (lowPairs.map (Pole.Native.entry true))
    (ps.map (Pole.Native.entry false)) l u (guide J.G) (book Records.polar) (book D)
    (Ring.all.map (arc J.Γ)) tariff J.p J.n

theorem checked {D : Ball.Data} {ps : List Patch} {l u : ℚ} {J : Job}
    (h : evaluate D ps l u J = true) :
    TinyNative.Cap.allowed Pole.Native.table (board ps l u) = true ∧
      validate D (board ps l u) J = true := by
  rw [evaluate,TinyNative.Cap.check] at h
  simp only [stash_eq,build_eq,peel_eq,finish_all_eq,Bool.and_eq_true] at h
  exact ⟨h.2.1,(Bool.and_eq_true ..).mpr ⟨h.1,h.2.2⟩⟩

end FastCheck

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

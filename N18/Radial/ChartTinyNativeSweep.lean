import N18.Radial.ChartTinyNativeKernel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole.Native

def tile (e : Edge) : TinyNative.Tile :=
  ⟨e.s,e.b,e.l,e.u,e.v,e.w,e.low,e.high⟩

theorem filter_eq {α β : Type} (f : α → β) (g : β → Bool) (h : α → Bool)
    (q : ∀ x, g (f x) = h x) (xs : List α) :
    (xs.map f).filter g = (xs.filter h).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons,ih,q]
    split <;> rfl

theorem rate_eq (U : Cells) (p : Vector) (i : Axis) :
    TinyNative.rate U p i = rate U p i := by
  simp only [TinyNative.rate,rate,sum_eq,weight_eq]

theorem prices_eq (U : Cells) (p : Vector) :
    (TinyNative.prices U p).val = prices U p := by
  simp only [TinyNative.prices,prices,stash_eq,Pole.cache_eq,best_eq,rate_eq]

theorem amount_eq (m : Vector) (a : Axis → ℚ) (p : ℚ) :
    TinyNative.amount tariff m a p = amount m a p := by
  simp only [TinyNative.amount,amount,sum_eq,weight_eq]

theorem samples_eq (m : Vector) (a : Axis → ℚ) :
    TinyNative.samples tariff m a = samples m a := by
  simp only [TinyNative.samples,samples,best_eq]

theorem choose_eq (m : Vector) (a : Axis → ℚ) (ps : List ℚ) :
    TinyNative.choose tariff m a ps = choose m a ps := by
  simp only [TinyNative.choose,choose,amount_eq]

theorem ceiling_eq (U : Cells) (m : Vector) :
    (TinyNative.ceiling tariff U m).val = ceiling U m := by
  simp only [TinyNative.ceiling,ceiling,stash_eq,Pole.cache_eq,best_eq,choose_eq,samples_eq]

theorem cap_eq (es : List Edge) : (TinyNative.cap (es.map tile)).val = massesCap es := by
  simp only [TinyNative.cap,massesCap,stash_eq,Pole.cache_eq,List.map_map,Function.comp_def]
  rfl

theorem drop_eq (e : Edge) (p : Vector) : (tile e).drop p = e.drop p := by
  simp only [TinyNative.Tile.drop,Edge.drop,dot_eq,tile]

theorem prune_eq (es : List Edge) (p : Vector) :
    TinyNative.prune (es.map tile) p = (prune es p).map tile :=
  filter_eq tile _ _ (fun e => by simp only [drop_eq]) es

theorem peel_eq (U : Cells) (n : ℕ) (es : List Edge) :
    TinyNative.peel tariff U n (es.map tile) = (peel U n es).map tile := by
  induction n generalizing es with
  | zero => rfl
  | succ n ih => rw [TinyNative.peel,cap_eq,ceiling_eq,prune_eq,peel,ih]

end Pole.Native

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

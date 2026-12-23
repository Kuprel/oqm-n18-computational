import N18.Radial.ChartTinyDeltaPortBound

namespace N18.Radial.TinyNative.Delta

namespace Port
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)

theorem add_eq (d : ℕ) (m : Index ℤ) (t : ℤ) (p : Current.Slice) :
    add d (100*Current.unit d) m (book m) t p = t + Current.part d m p := by
  unfold add
  split
  · next i x k y h =>
    simp only [pair_eq _ _ _ _ h,Current.part,show List.finRange 3 = [0,1,2] from by decide,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
  rfl

theorem fold_eq (d : ℕ) (m : Index ℤ) (ts : List Current.Slice) (a : ℤ) :
    ts.foldl (add d (100*Current.unit d) m (book m)) a =
      a + (ts.map (Current.part d m)).sum := by
  induction ts generalizing a with
  | nil => simp
  | cons p ps ih => rw [List.foldl_cons,add_eq,ih,List.map_cons,List.sum_cons,add_assoc]

theorem quote_eq (d : ℕ) (m : Index ℤ) (ps : List Current.Slice) :
    quote d m ps = Current.quote d m ps := by
  simp only [quote,fold_eq,zero_add,Current.quote]

theorem front_eq (x : Wind) (ts : List Sky.Tile) :
    front x ts = Sky.prepare x ts := by
  simp only [front,prepare,choose,quote_eq,Sky.prepare,Shade.prepare,Shade.choose]

theorem check_eq (s : ℚ) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :
    check s x a j n qs = Inlet.check s x a j n qs := by
  simp only [check,Inlet.check,front_eq,Bounds.retainedClips_eq,Incremental.retainedClips_eq]

end Port
end N18.Radial.TinyNative.Delta

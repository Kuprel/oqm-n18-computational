import N18.Radial.ChartMidShortCost
import N18.Radial.ChartMidRollingSum

namespace N18.Radial.TinyNative.Delta.Quick.Incremental

theorem changed_eq (u v : Values) (k : Key) (j : Fin 3) (f : Axis → ℚ) :
    adjust (changed u v k j) f =
      f (k,true,j) * ((v.get k).get j - (u.get k).get j) +
      f (k,false,j) * ((v.get k).get j - (u.get k).get j) := by
  by_cases h : (v.get k).get j = (u.get k).get j <;> simp [adjust,changed,h]

theorem adjust_append (a b : List Change) (f : Axis → ℚ) :
    adjust (a ++ b) f = adjust a f + adjust b f := by
  simp [adjust]

theorem adjust_keys (u v : Values) (ks : List Key) (f : Axis → ℚ) :
    adjust (ks.flatMap fun k => changed u v k 0 ++ changed u v k 1 ++ changed u v k 2) f =
      (ks.map fun k => bySlot (fun j => f (k,j) * entry v (k,j))).sum -
      (ks.map fun k => bySlot (fun j => f (k,j) * entry u (k,j))).sum := by
  induction ks with
  | nil => simp [adjust]
  | cons k ks ih =>
    simp only [List.flatMap_cons,adjust_append,changed_eq,ih,List.map_cons,List.sum_cons,bySlot,entry]
    ring

theorem adjust_eq (u v : Values) (f : Axis → ℚ) :
    adjust (changes u v) f =
      sum (fun j => f j * entry v j) - sum (fun j => f j * entry u j) :=
  adjust_keys u v (List.finRange 22) f

theorem dual_eq (t : Vec) (b : Bool) (v : Values) (a : Axis → ℚ) (lam : ℚ) :
    dual t b v a lam = max 0 lam * quota b +
      sum (fun j => coefficient t b a (max 0 lam) j * entry v j) := by
  simp only [dual,coefficient]
  congr 2
  funext j
  split
  · next h => simp [h]
  · rfl

theorem reprice_eq (t : Vec) (b : Bool) (u v : Values) (a : Axis → ℚ) :
    reprice t b v a (quote t b u a) (changes u v) = quote t b v a := by
  by_cases h : proposal t b v a = (quote t b u a).lambda
  · simp only [reprice,if_pos h]
    change proposal t b v a = proposal t b u a at h
    simp only [quote,h,adjust_eq,dual_eq]
    congr 1
    ring
  · simp only [reprice,if_neg h]
    rfl

end N18.Radial.TinyNative.Delta.Quick.Incremental

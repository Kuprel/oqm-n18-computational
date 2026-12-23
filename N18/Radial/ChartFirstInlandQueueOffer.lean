import N18.Radial.ChartFirstInlandQueueSort

namespace N18.Radial.TinyNative.Delta.Quick.Queue

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

def live (v : Values) (q : Quote) := decide (entry v q.2 ≠ 0)

def line (w : Values) (q : Quote) := (q.1,entry w q.2)

theorem plain_seek (v w : Values) (xs : Order) (x : ℚ) :
    seek v w xs x = probePrice ((xs.filter (live v)).map (line w)) x := by
  induction xs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : entry v q.2 = 0 <;>
      simp [seek,live,line,h,probePrice,ih]

theorem sorted_seek (v w : Values) (xs : Order) (x : ℚ) :
    seek v w (xs.mergeSort prior) x =
      probePrice (((xs.filter (live v)).map (line w)).mergeSort fun u z => u.1 ≥ z.1) x := by
  rw [plain_seek,filter_sorted,List.map_mergeSort (f := line w) (r := prior) (l := xs.filter (live v)) (s := fun u z : ℚ × ℚ => u.1 ≥ z.1)
    (fun _ _ _ _ => rfl)]

theorem live_rates (t : Vec) (b : Bool) (v : Values) (a : Axis → ℚ)
    (k : Key) (js : List (Fin 3)) :
    (((js.map fun j => (a (k,true,j) / tariff t b k, (k,true,j)) : Order).filter (live v)).map
       (line (weights t b v))) =
    js.filterMap (fun j => if entry v (k,true,j) = 0 then none
      else some (a (k,true,j) / tariff t b k, 2*tariff t b k*entry v (k,true,j))) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases h : entry v (k,true,j) = 0 <;>
      simp only [List.map_cons,List.filterMap_cons,List.filter_cons,live,weights,entry,create] at h ih ⊢ <;>
      simp [h,ih]
    simp only [line,entry,get_ofFn]

theorem proposal_eq (t : Vec) (b : Bool) (v : Values) (a : Axis → ℚ) :
    seek v (weights t b v) ((prices t b a).mergeSort prior) (quota b) =
    proposal t b v a := by
  rw [sorted_seek]
  simp only [prices,proposal,List.filter_flatMap,List.map_flatMap]
  congr 3
  funext i
  split
  · rfl
  · exact live_rates ..

end N18.Radial.TinyNative.Delta.Quick.Queue

import N18.Radial.ChartTinyDeltaBeacon
import N18.Radial.ChartTinyDeltaPortSum

namespace N18.Radial.TinyNative.Delta.Beacon
open Quick Current
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem three_eq (d : ℕ) (x a y b z c : ℤ) :
    three d (100*Current.unit d) x a y b z c = Current.bound d [(x,a),(y,b),(z,c)] := by
  simp only [three,Port.cut_eq,Current.bound,List.foldl_cons,List.foldl_nil,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem triple_eq (d : ℕ) (m : Index ℤ) (p : Slice) (j : Fin 3)
    {i k a : Key} {x y z : ℤ} (h : p.caps = [(i,x),(k,y),(a,z)]) :
    triple d (100*Current.unit d) p x ((Port.book m).get i) y ((Port.book m).get k)
      z ((Port.book m).get a) j = Current.fee d m p j := by
  simp only [triple,three_eq,Port.book,get_ofFn,Port.price_eq,Current.fee,Current.level,h,
    List.map_cons,List.map_nil]

theorem add_eq (d : ℕ) (m : Index ℤ) (t : ℤ) (p : Slice) :
    add d (100*Current.unit d) m (Port.book m) t p = Port.add d (100*Current.unit d) m (Port.book m) t p := by
  unfold add
  split
  · next i x k y a z h =>
    simp only [Port.add_eq,triple_eq _ _ _ _ h,Current.part,show List.finRange 3 = [0,1,2] from by decide,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
  rfl

theorem total_eq (d : ℕ) (m : Index ℤ) :
    total d (100*Current.unit d) m (Port.book m) = Moor.add d (100*Current.unit d) m (Port.book m) := by
  funext v p
  cases p with
  | one a => exact add_eq d m v a
  | many => rfl

theorem quote_eq (d : ℕ) (m : Index ℤ) (ps : List Moor.Batch) :
    quote d m ps = Moor.quote d m ps := by simp only [quote,Moor.quote,total_eq]

theorem prepare_eq (U : Cells) (ps : List Vane.Pane) :
    prepare U ps = Moor.prepare U ps := by
  simp only [prepare,Moor.prepare,choose,Moor.choose,quote_eq]

end N18.Radial.TinyNative.Delta.Beacon

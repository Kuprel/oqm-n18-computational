import N18.Radial.ChartTinyDeltaPort
import N18.Radial.ChartTinyDeltaInletProof
import N18.Radial.ChartFirstInlandBoundsProof

namespace N18.Radial.TinyNative.Delta

namespace Port
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_ofFn)

theorem price_eq (y : Fast.Word) (a b : ℤ) : price y (line a b) = Current.roof y a b := by
  change (if a-b = 0 then (a+b)*radix else
    (a+b)*radix + (if a-b < 0 then min y.a y.b else max y.a y.b)*(a-b)) = _
  rw [Current.roof]
  rcases lt_trichotomy a b with h|h|h
  · rw [if_neg (sub_ne_zero.mpr h.ne),if_pos (sub_neg.mpr h),if_pos h.le]
  · simp [h]
  rw [if_neg (sub_ne_zero.mpr h.ne'),if_neg (not_lt.mpr (sub_nonneg.mpr h.le)),if_neg h.not_ge]

theorem cut_eq (x a b : ℤ) : cut x a b = x*(a-b) := by
  unfold cut
  split
  · next h => rw [h,sub_self,mul_zero]
  rfl

theorem two_eq (d : ℕ) (x a y b : ℤ) :
    two d (100*Current.unit d) x a y b = Current.bound d [(x,a),(y,b)] := by
  simp only [two,cut_eq,Current.bound,List.foldl_cons,List.foldl_nil,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem pair_eq (d : ℕ) (m : Index ℤ) (p : Current.Slice) (j : Fin 3)
    {i k : Key} {x y : ℤ} (h : p.caps = [(i,x),(k,y)]) :
    pair d (100*Current.unit d) p x ((book m).get i) y ((book m).get k) j =
      Current.fee d m p j := by
  simp only [pair,two_eq,book,get_ofFn,price_eq,Current.fee,Current.level,h,
    List.map_cons,List.map_nil]

end Port
end N18.Radial.TinyNative.Delta

import N18.Radial.ChartTinyDeltaCurrentRoof

namespace N18.Radial.TinyNative.Delta


namespace Current
open Quick N18.Radial.TinyNative.Delta.Directed
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny
open Pole.Native (get_eq get_ofFn)
open Arch.Fleet (radix_q rat_mono)

variable {α : Type} {d : ℕ} {xs : List α} {a : α → ℤ × ℤ} {b : α → ℚ × ℚ}

theorem sums {f : α → ℤ} {g : α → ℚ} {k : ℚ}
    (h : ∀ x ∈ xs, (f x : ℚ) = g x * k) :
    (↑(xs.map f).sum:ℚ) = (xs.map g).sum * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,
      h x (List.mem_cons_self ..),ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),add_mul]

theorem low (hk : 0 ≤ (unit d : ℚ))
    (h : ∀ x ∈ xs, ((a x).2:ℚ) = (b x).2 * unit d)
    {i : ℤ} {j : ℚ} (e : (i:ℚ) = j * unit d) :
    (↑((xs.map a).foldl (fun x y => min x y.2) i) : ℚ) =
      ((xs.map b).foldl (fun x y => min x y.2) j) * unit d := by
  induction xs generalizing i j with
  | nil => exact e
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.foldl_cons,List.foldl_cons]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (min_eq hk e (h x (List.mem_cons_self ..)))

theorem high (hk : 0 ≤ (unit d : ℚ))
    (h : ∀ x ∈ xs, ((a x).2:ℚ) = (b x).2 * unit d)
    {i : ℤ} {j : ℚ} (e : (i:ℚ) = j * unit d) :
    (↑((xs.map a).foldl (fun x y => max x y.2) i) : ℚ) =
      ((xs.map b).foldl (fun x y => max x y.2) j) * unit d := by
  induction xs generalizing i j with
  | nil => exact e
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.foldl_cons,List.foldl_cons]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (max_eq hk e (h x (List.mem_cons_self ..)))

theorem bound_eq (hk : 0 ≤ (unit d : ℚ))
    (hf : ∀ x ∈ xs, ((a x).1:ℚ) = (b x).1 * d)
    (h : ∀ x ∈ xs, ((a x).2:ℚ) = (b x).2 * unit d) :
    (bound d (xs.map a) : ℚ) = Envelope.bound (xs.map b) * ((unit d:ℚ)*d) := by
  have e := low hk h (i := 100 * unit d) (j := 100) (by simp)
  have f := high hk h (i := 0) (j := 0) (by simp)
  rw [bound,Envelope.bound]
  refine min_eq (mul_nonneg hk (by positivity)) ?_ ?_
  · rw [Int.cast_mul,Int.cast_natCast,f,mul_assoc]
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,e,List.map_map,List.map_map,
    add_mul,mul_assoc]
  refine congrArg (_ + ·) (sums ?_)
  intro x hx
  simp only [Function.comp_apply,Int.cast_mul,Int.cast_sub,e,hf x hx,h x hx]
  ring

end Current
end N18.Radial.TinyNative.Delta

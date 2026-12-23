import N18.Radial.ChartFirstInlandHull
import N18.Radial.ChartFirstInlandQueueProof
import N18.Radial.ChartMidTickScale

namespace N18.Radial.TinyNative.Delta.Quick.Hull

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem common_pos (f : Axis → ℚ) (xs : List Axis) : 0 < common f xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons i xs ih => exact Nat.lcm_pos (f i).den_pos ih

theorem common_dvd {f : Axis → ℚ} {xs : List Axis} {i : Axis} (h : i ∈ xs) :
    (f i).den ∣ common f xs := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    rcases List.mem_cons.mp h with rfl|hi
    · exact Nat.dvd_lcm_left _ _
    exact dvd_trans (ih hi) (Nat.dvd_lcm_right _ _)

theorem scaled_eq {x : ℚ} {d : ℕ} (h : x.den ∣ d) : (scaled d x : ℚ) = x * d := by
  simp only [scaled,Int.cast_mul,Int.cast_natCast,Ticks.num_eq,mul_assoc,← Nat.cast_mul,
    Nat.mul_div_cancel' h]

theorem weights (v : Values) {i : Axis} (h : i ∈ axes) :
    ((entry (fund v).w i : ℤ) : ℚ) = entry v i * (fund v).d := by
  simp only [fund,create,entry,get_ofFn]
  exact scaled_eq (common_dvd (f:=entry v) h)

theorem axes_sum (f : Axis → ℚ) : (axes.map f).sum = sum f := by
  unfold axes sum total
  induction List.finRange 22 with
  | nil => simp
  | cons k ks ih => simp [List.flatMap_cons,axesOf,bySlot,ih,add_assoc]

theorem scaled_max (a z x : ℚ) (d : ℕ) (ha : a.den ∣ d) (hz : z.den ∣ d) :
    ((max 0 (scaled d a * (x.den:ℤ) - scaled d z * x.num):ℤ):ℚ) =
      max 0 (a - x*z) * (d*x.den : ℕ) := by
  have hm : Monotone (fun r : ℚ => r * (d*x.den : ℕ)) :=
    fun _ _ h => mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  rw [hm.map_max]
  push_cast
  rw [scaled_eq ha,scaled_eq hz,Ticks.num_eq]
  congr 1
  · ring
  ring

def unitPrice (a z : Axis → ℚ) (x : ℚ) (v : Values) (i : Axis) :=
  max 0 (a i - x*z i)*entry v i

theorem one_cast (a z : Axis → ℚ) (x : ℚ) (v : Values) (d : ℕ) (i : Axis)
    (ha : (a i).den ∣ d) (hz : (z i).den ∣ d) (h : i ∈ axes) (k : ℤ) :
    (advance (fund v) x k ⟨i,scaled d (a i),scaled d (z i)⟩ : ℚ) =
      k + unitPrice a z x v i * (d*x.den*(fund v).d : ℕ) := by
  have e : ∀ u r : ℤ, (if u = 0 then k else k+r*u) = k + r*u := by
    intro u r
    split <;> simp_all
  rw [advance,e,Int.cast_add,Int.cast_mul,scaled_max _ _ _ _ ha hz,weights v h]
  unfold unitPrice
  push_cast
  ring

end N18.Radial.TinyNative.Delta.Quick.Hull

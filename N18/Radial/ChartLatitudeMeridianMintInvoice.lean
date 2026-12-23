import N18.Radial.ChartLatitudeMeridianMintNumbers

namespace N18.Radial.TinyNative.Delta.Meridian.Mint
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (sum_eq)
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem full (a t m : Index Int) (x : Int) (j : Axis) :
    debit a t m x j = max 0 (a.get j * unit - x * t.get j) * m.get j := by
  simp only [debit]; split
  · next h => rw [h,mul_zero]
  · rfl

theorem scale_line (a r w d n x : ℚ) (h : 0 < d) :
    max 0 (a*d*unit-x*(r*d)) * (w*n) =
      max 0 (a-x/unit*r)*w*(d*unit*n) := by
  have hp := unit_pos
  have E : a*d*unit-x*(r*d) = (a-x/unit*r)*(d*unit) := by
    field_simp
  rw [E,← zero_mul (d*unit),← max_mul_of_nonneg _ _ (mul_pos h hp).le]
  rw [zero_mul]
  ac_rfl

theorem total (t : Vec) (U : Cells) (i : Axis) (b : Bool) (m : Axis → ℚ) (x : Int) :
    let s := prepare t U
    let z := funds m
    (addUp (debit (s.a.get i) (s.rate b) z.v x) : ℚ) /
        ((s.d:ℚ)*unit*z.n) =
      TinyNative.sum (fun j => max 0 (U i j - (x:ℚ)/unit * Delta.tariff t b j.1) * m j) := by
  dsimp only
  rw [div_eq_iff (mul_pos (mul_pos (d_pos t U) unit_pos) (n_pos m)).ne',
    add_eq,sum_eq,sum_eq,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [full,Int.cast_mul,Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_mul,
    Int.cast_mul,kernel,duty,value]
  exact scale_line _ _ _ _ _ _ (d_pos t U)

theorem charge_eq (t : Vec) (U : Cells) (i : Axis) (b : Bool) (m : Axis → ℚ) (l : Int) :
    charge (prepare t U) (funds m) i b l =
      Journal.offered t b m (U i) ((max 0 l:ℤ) / (unit:ℚ)) := by
  have hx : (0:ℚ) ≤ (max 0 l:ℤ) / (unit:ℚ) :=
    div_nonneg (by exact_mod_cast le_max_left (0:ℤ) l) unit_pos.le
  unfold charge Journal.offered
  dsimp only
  rw [max_eq_right hx]
  exact congrArg (_ + ·) (total t U i b m (max 0 l))

end N18.Radial.TinyNative.Delta.Meridian.Mint

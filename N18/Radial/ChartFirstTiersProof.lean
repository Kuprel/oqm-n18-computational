import N18.Radial.ChartFirstTiers
import N18.Radial.ChartFirstPreparedRun

namespace N18.Radial.Fast.PriceRows.Tiers

open Refine N18.Interpolation.LabelLaw.Ball.Chart

variable {n : ℕ}

theorem previous_eq (D : Sheet n) (k : Fin n) (h : k.val ≠ 0) :
    (D.accumulate true).atKey (previous k) = (D.accumulate false).atKey k := by
  funext a
  simp only [Sheet.accumulate,Sheet.atKey_ok]
  apply congrArg (fun f => Fin.foldl n f (0 : ℤ))
  funext v j
  have e : (j < previous k ∨ j = previous k) ↔ j < k := by
    simp only [previous,Fin.lt_def,Fin.ext_iff]
    omega
  simp [e]

theorem average_eq (D : Sheet n) (f : (Axis → ℤ) → Axis → ℤ) :
    average D f = Sheet.tabulate (fun k i =>
      up (f ((D.accumulate true).atKey k) i + f ((D.accumulate false).atKey k) i) 2) := by
  simp only [average,Sheet.atKey_ok]
  apply congrArg (@Sheet.tabulate n)
  funext k i
  split
  · rfl
  · rename_i h
    rw [previous_eq D k h]

theorem front_eq (k u : Axis → ℤ) :
    subtotal k u true = Market.sumRow (fun j => (if j.1.val < 9 then k j else 0) * u j) := by
  unfold subtotal Market.sumRow
  apply congrArg (fun f => Fin.foldl 22 f (0 : ℤ))
  funext v j
  by_cases h : j.val < 9 <;> simp [h,fold6]

theorem back_eq (k u : Axis → ℤ) :
    subtotal k u false = Market.sumRow (fun j => (if j.1.val < 9 then 0 else k j) * u j) := by
  unfold subtotal Market.sumRow
  apply congrArg (fun f => Fin.foldl 22 f (0 : ℤ))
  funext v j
  by_cases h : j.val < 9 <;> simp [h,fold6]

theorem price_eq (M : Market) (z : Sheet 1) : price M z = M.price z := by
  funext u i
  simp only [price,Market.price,front_eq,back_eq]

theorem actual_eq (M : Market) (D : Totals n) (q : ℕ) : actual M D q = M.actual D q := by
  simp only [actual,price_eq,average_eq,Market.actual]

theorem axis_eq (i : Axis) : axisAt (number i) = i := Batch.axisAt_eq i

theorem prices_eq (B : Book n) (R : Reserve) (M : Market) (W : Sheet 1) (q : ℕ) :
    prices B R M W q = Cap.prices B R M W q := by
  simp only [prices,Cap.prices,average_eq,cache_ok,axis_eq]
  rfl

end N18.Radial.Fast.PriceRows.Tiers

import N18.Radial.ChartFastMarket
import N18.Radial.ChartFastNet

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {n : ℕ}

theorem Sheet.tabulate_ok (f : Fin n → Axis → ℤ) :
    (Sheet.tabulate f).see = Batch.Ledger.tabulate f := rfl

theorem Sheet.accumulate_ok (D : Sheet n) (b : Bool) :
    (D.accumulate b).see = Batch.accumulate D.see b := rfl

theorem Sheet.atKey_ok (f : Fin n → Axis → ℤ) :
    (Sheet.tabulate f).atKey = f := by
  change (Sheet.tabulate f).see.atKey = f
  rw [Sheet.tabulate_ok,Batch.Ledger.tabulate_eq]

def formMarket (A : Fixed.ArrayK) : Market :=
  let t : Sheet 132 := Sheet.tabulate fun k => A (axisAt k.val)
  let a := fun i => t.atKey ⟨number i,number_lt i⟩
  ⟨t,Sheet.tabulate (fun _ => Fixed.rate a),Sheet.tabulate (fun _ => Fixed.base a)⟩

variable (A : Fixed.ArrayK)

theorem market_key : (formMarket A).key = Batch.cacheMatrix A := rfl

theorem market_rate : (formMarket A).rate.atKey 0 = Fixed.rate (Batch.cacheMatrix A) := by
  rw [← market_key]
  unfold formMarket
  rw [Sheet.atKey_ok]
  rfl

theorem market_base : (formMarket A).base.atKey 0 = Fixed.base (Batch.cacheMatrix A) := by
  rw [← market_key]
  unfold formMarket
  rw [Sheet.atKey_ok]
  rfl

variable (D : Totals n) (q : ℕ)

theorem market_levels :
    ((formMarket A).levels (up (q*scale57) 1000000 + D.spare) D.zero).atKey 0 =
      Batch.cached (D.see.levels (Batch.cacheMatrix A) q) := by
  rw [Market.levels,Sheet.atKey_ok,market_rate,market_base,Batch.cached_eq]
  rfl

theorem market_price (z : Sheet 1) (u : Axis → ℤ) (i : Axis) :
    (formMarket A).price z u i =
    Batch.filterTotal (Batch.cacheMatrix A) (z.atKey 0) u i := rfl

theorem market_ok :
    ((formMarket A).actual D q).see = D.see.actual A q := by
  rw [Market.actual,Sheet.tabulate_ok,Batch.Count.actual]
  refine congrArg (@Batch.Ledger.tabulate n) ?_
  funext k i
  simp only [market_price,market_levels]
  simp only [Sheet.key_ok, Sheet.accumulate_ok]
  rfl

theorem market_test (V : Sheet n) :
    V.passes ((formMarket A).actual D q) = D.see.passes A q V.see := by
  rw [Batch.Count.passes,← market_ok A D q]
  rfl

end N18.Radial.Fast

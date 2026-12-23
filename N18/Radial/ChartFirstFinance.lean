import N18.Radial.ChartFirstAllowance

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


variable {n : ℕ} (L : Layout) (B : Book n) {A : Fixed.ArrayK}
    {r : ℝ} {ps : List Offers.Patch} (h : Pay.Matrix A r ps) (q : ℕ)

theorem estimate_ok (u : Bool) (k : Fin n) (i : Axis) :
    (system L h).query (Ranked.Factors.running (ledger B) u k)
      (fun a => Fixed.real (limit L A (quantize q) a)) i ≤ Fixed.real (estimate L B A q u k i) := by
  have e : Ranked.Factors.running (ledger B) u k =
      fun i => mass (cumulative B.table.atKey u k i) := funext (cumulative_ok _ u k)
  rw [e]
  exact query_ok L h _ _ i

theorem price_bound (k : Fin n) (i : Axis) :
    (system L h).prices (ledger B) (fun a => Fixed.real (limit L A (quantize q) a)) k i ≤
      values (prices L B A q) k i := by
  rw [values,prices_eq]
  exact Pay.average (estimate_ok L B h q true k i) (estimate_ok L B h q false k i)

theorem verification {f : ℤ → Bool}
    (g : B.verify (allowance (Fast.board L)) (Fast.formMarket A) q f = true) :
    (∀ k i, 0 ≤ values (prices L B A q) k i) ∧ f (B.due (prices L B A q)) = true := by
  rw [Book.verify,Bool.and_eq_true] at g
  refine ⟨?_,g.2⟩
  intro k i
  let D := B.balance (allowance (Fast.board L))
  have e := (Fast.market_test A D q (prices L B A q)).symm.trans g.1
  exact Fixed.real_zero.ge.trans (Fixed.real_le (Batch.Count.passes_ok e k i).1)

def fits (s l γ : ℕ) (η : ℚ) (z : ℤ) :=
  decide ((z:ℚ)/((Fixed.unit:ℚ)*Fixed.Circle.scale) + η ≤
    Pay.resolution γ * (Pay.resolution l - epsilon s))

theorem fits_ok {s l γ : ℕ} {η : ℚ} {z : ℤ} (g : fits s l γ η z = true) :
    convertUnits z + η ≤ rad γ * (rad l - Layout.sizeError (rad s)) := by
  have e := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true g)
  push_cast at e
  rw [res_ok,res_ok,epsilon_ok] at e
  exact e

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

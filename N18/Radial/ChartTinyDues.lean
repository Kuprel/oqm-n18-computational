import N18.Radial.ChartTinyCells
import N18.Radial.ChartTinyBudget

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

def tariff : Vector := cache fun k =>
  if k.val < 9 then min ((catalogue k).m / (19/200:ℚ)) 1 / (381/400) else 0

theorem tariff_eq (k : KeyId) : (tariff k:ℝ) = sizeFee true k := by
  simp only [tariff,cache_eq,sizeFee,if_true]
  split <;> push_cast <;> rfl

def amount (m : Vector) (a : Axis → ℚ) (p : ℚ) : ℚ :=
  let q := max 0 p
  q * (27/2000) +
    ∑ j : Axis, if m j.1 = 0 then 0 else
      max 0 (a j - q * tariff j.1) * (weight j.2 * m j.1)

def samples (m : Vector) (a : Axis → ℚ) : List ℚ :=
  (((List.finRange 22).filter fun k =>
    decide (0 < k.val ∧ k.val < 9 ∧ 0 < m k))).map
      (fun k => largest (fun j : Slot => a (k,j) / tariff k))

def choose (m : Vector) (a : Axis → ℚ) (ps : List ℚ) :=
  ps.foldr (fun p x => min (amount m a p) x) (amount m a 0)

/-- Minimize an upper bound over selected dual multipliers. Any
omitted multiplier merely weakens the resulting exclusion. -/
def ceiling (U : Cells) (m : Vector) : Vector := cache fun k => largest fun j : Slot =>
  let a := U (k,j)
  choose m a (samples m a)

variable {U : Cells} {K : Rates} {m : Vector} {A : Set Table} {d : Table → ℝ}
    (h : Fits U K) (ha : Obstruction K d A) (hc : ∀ i, masses A i ≤ spread m i)

include h ha hc

theorem amount_ok (i : Axis) (p : ℚ) :
    quote K (masses A) i ≤ (amount m (U i) p : ℝ) := by
  let q := max 0 p
  have hv := ha.cap hc (K i) true (p := (q:ℝ)) (by exact_mod_cast (le_max_left (0:ℚ) p))
  apply le_trans hv
  rw [amount,Rat.cast_add,Rat.cast_sum]
  refine le_of_eq (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_))
  · simp [q,sizeLimit]
  intro j _
  split
  · rename_i e
    simp [spread,e]
  · unfold spread
    push_cast
    rw [weight_eq,tariff_eq,h i j]
    simp [q]

theorem choose_ok (i : Axis) (ps : List ℚ) :
    quote K (masses A) i ≤ (choose m (U i) ps : ℝ) := by
  induction ps with
  | nil => exact amount_ok h ha hc i 0
  | cons p ps ih =>
    rw [choose,List.foldr_cons,Rat.cast_min]
    exact le_min (amount_ok h ha hc i p) ih

theorem ceiling_ok (i : Axis) :
    quote K (masses A) i ≤ flat (ceiling U m) i := by
  rw [flat,ceiling,cache_eq]
  refine le_trans (choose_ok h ha hc i (samples m (U i))) ?_
  exact_mod_cast le_largest
    (fun j : Slot => choose m (U (i.1,j)) (samples m (U (i.1,j)))) i.2

def peel (U : Cells) : ℕ → List Edge → List Edge
  | 0,es => es
  | n+1,es => peel U n (prune es (ceiling U (massesCap es)))

omit hc in
theorem peel_ok (n : ℕ) {es : List Edge} (g : Covers A d es) : Covers A d (peel U n es) := by
  induction n generalizing es with
  | zero => exact g
  | succ n ih =>
    rw [peel]
    exact ih (g.next ha (ceiling_ok h ha g.cap))

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

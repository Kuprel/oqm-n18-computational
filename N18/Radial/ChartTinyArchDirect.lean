import N18.Radial.ChartTinyArchBudget

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

theorem upper_le {e : Envelope} {x y : ℤ} (hx : rat x = e.weights.low)
    (hy : rat y = e.weights.high) (p : Prices) :
    e.upper (labels p) ≤ rat (({readBasis e with x := x, y := y}).upper p) := by
  let vs := e.caps.map fun k => (k.2,Quick.price x y (p.get k.1))
  refine le_trans (b := Envelope.bound (vs.map standard)) (le_of_eq ?_) ?_
  · simp only [vs,List.map_map,Function.comp_def,standard,priced,hx,hy,Envelope.upper]
  refine (budget_bound vs).trans (le_trans (price4_up _) (le_of_eq ?_))
  simp only [vs,adjust,List.map_map,Function.comp_def,Quick.Basis.upper,readBasis]

theorem find_le (xs : List (KeyId × ℚ)) (i : KeyId) :
    Envelope.height xs i ≤ rat (Quick.find (xs.map fun k => (k.1,Quick.up k.2)) i) := by
  induction xs with
  | nil => simp [Envelope.height,Quick.find,rat]
  | cons k ks ih =>
    rcases k with ⟨j,v⟩
    by_cases e : i = j
    · simp only [List.map_cons,Envelope.height,Quick.find,if_pos e,if_pos e.symm]
      exact le_up v
    simp only [List.map_cons,Envelope.height,Quick.find,if_neg e,if_neg (Ne.symm e)]
    exact ih

theorem height_nn {xs : List (KeyId × ℚ)} (h : ∀ k ∈ xs, 0 ≤ k.2) (i : KeyId) :
    0 ≤ Envelope.height xs i := by
  induction xs with
  | nil => exact le_rfl
  | cons k ks ih =>
    rcases k with ⟨j,v⟩
    by_cases e : i = j
    · simp only [Envelope.height,if_pos e.symm]
      exact h _ (List.mem_cons_self ..)
    simp only [Envelope.height,if_neg (Ne.symm e)]
    exact ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

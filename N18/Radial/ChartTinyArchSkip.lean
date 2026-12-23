import N18.Radial.ChartTinyArchVertexOrder
import N18.Radial.ChartTinyArchFence
import N18.Radial.ChartTinyArchFold

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

open TinyNative.Delta.Sweep
theorem consume_groups {l h v : ℤ} (hn : 0 ≤ v) (ord : 0 < h → l ≤ h)
    (n : ℕ) (cs : List Control) (r : ℤ) (hr : 0 ≤ r) (len : cs.length ≤ n) :
    consume l h v (groups n cs) r = Rank.maximum l h v cs r := by
  induction n generalizing cs r with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero (by omega : cs.length = 0); rfl
  | succ n ih =>
    cases cs with
    | nil => rfl
    | cons g gs =>
      let xs := (g::gs).take Sweep.size
      let ys := (g::gs).drop Sweep.size
      have eq : xs ++ ys = g::gs := List.take_append_drop .. 
      have k : ys.length ≤ n := by
        simp only [ys,List.length_drop,Sweep.size,List.length_cons] at *
        omega
      rw [groups,consume]
      let u := fence xs
      have same : (if 0 ≤ Rank.bound l h u.a (u.b*v) && Rank.bound l h u.a (u.b*v) ≤ r
          then r else Rank.maximum l h v xs r) = Rank.maximum l h v xs r := by
        split
        · next ok =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
          symm
          refine max_least l h v xs r (fun c hc => ?_)
          obtain ⟨a,b⟩ := inside_fence xs c hc
          exact dominated ord a (mul_le_mul_of_nonneg_right b hn) ok.1 ok.2
        rfl
      change (if 0 ≤ _ then consume l h v (groups n ys) _ else -1) = _
      rw [same]
      conv => rhs; rw [← eq,max_cat l h v xs ys r hr]
      split
      · next hw => exact ih ys _ hw k
      rfl

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

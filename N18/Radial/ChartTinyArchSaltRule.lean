import N18.Radial.ChartTinyArchSaltTensor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Signed
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Finset Arch.Orbit

def mild (K : Bank.Rates) (i j : Axis) :=
  envelope i.1 j.1 (K (i.1,true,i.2.2) (j.1,true,j.2.2))
    (K (i.1,true,i.2.2) (j.1,false,j.2.2)) i.2.2 j.2.2

theorem angled (r : ℝ) (ps : List Patch) (k l : Fin 22) {R S : Frame}
    (hR : Interior R) (hS : Interior S)
    (hr : Phase.x R ≤ edge k) (hs : Phase.x S ≤ edge l) :
    Phase.tensor R S (fun i j => Bank.both r ps (k,i) (l,j)) ≤
      Phase.tensor R S (fun i j => mild (Bank.both r ps) (k,i) (l,j)) := by
  obtain ⟨a,b,u,h⟩ := Arch.Orbit.decomposed r ps k l
  have e (p : Fin 3) (q : Fin 3) (t : ℝ) :
      envelope k l (a+t) (b+t) p q = envelope k l a b p q + t := by
    rw [envelope,envelope,← max_add_add_right]
    unfold mix
    congr 1 <;> ring
  simp only [mild,h,Bool.true_eq_false,if_true,if_false,e]
  rw [Phase.tensor_add,Phase.tensor_add]
  exact add_le_add (interpolated hR hS hr hs a b) le_rfl

def sheltered (X : Table) := Interior X.1.1 ∧
  ∀ k : Fin 22, k.val < 16 → 0 < baseWeight k X → Phase.x X.1.1 ≤ edge k

def rule (K : Bank.Rates) (i j : Axis) :=
  if Salt.joined i.1 j.1 then mild K i j else averaged K i j

theorem bounded (r : ℝ) (ps : List Patch) {X Y : Table} (hx : sheltered X) (hy : sheltered Y) :
    link (Bank.both r ps) mark (X,Y) ≤ link (rule (Bank.both r ps)) mark (X,Y) := by
  rw [group,group]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  by_cases hj : Salt.joined k l = true
  · have f : k.val < 16 ∧ l.val < 16 := by
      unfold Salt.joined at hj
      have hh := of_decide_eq_true hj
      omega
    rcases (weight_nn k X).eq_or_lt with e|e
    · simp [← e]
    rcases (weight_nn l Y).eq_or_lt with d|d
    · simp [← d]
    simp only [rule,hj,if_true]
    exact mul_le_mul_of_nonneg_left (angled r ps k l hx.1 hy.1 (hx.2 k f.1 e) (hy.2 l f.2 d))
      (mul_nonneg e.le d.le)
  simp only [rule,hj]
  exact mul_le_mul_of_nonneg_left (Arch.Orbit.angular r ps k l _ _)
    (mul_nonneg (weight_nn k X) (weight_nn l Y))

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

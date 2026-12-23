import N18.Radial.ChartFirstStep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Pay Fixed Fast.Refine


variable {n : ℕ} {H : Axis → ℝ} {w : Fast.Weights}

structure Encloses (w : Fast.Weights) (H : Axis → ℝ) : Prop where
  disjoint : w.first ≠ w.second
  pos : 0 < w.weight
  nn : ∀ i, 0 ≤ H i
  le : ∀ i, H i ≤ real (axisWord w i)

def placed (w : Fast.Weights) (H : Axis → ℝ) (s : Split (Fin n)) (k : Fin n) (i : Axis) :=
  s.weights k * (mass w.weight * H i)

theorem placed_sum (w : Fast.Weights) (H : Axis → ℝ) (s : Split (Fin n)) :
    combine (placed w H s) = fun i => mass w.weight * H i := by
  funext i
  simp only [combine,placed,← sum_mul,s.total,one_mul]

variable {p : Fast.Piece n} (h : Encloses w H) (hp : p.see.good w.weight)

include h hp

theorem placed_bound (B : Book n) (m : ℤ) (k : Fin n) (i : Axis) :
    placed w H (Share.split h.pos hp) k i ≤
      (ledger (B.push w p m) - ledger B) k i := by
  rw [Pi.sub_apply,Pi.sub_apply,ledger,ledger,Book.push,update_eq w i h.disjoint,
    mass_add,add_sub_cancel_left,placed,mul_comm, mul_comm (mass _)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.le i) (mass_pos h.pos).le)
    ((Share.split h.pos hp).nonneg k)).trans (Share.alloc_bound h.pos hp k _)

theorem placed_cost (V : Fast.Sheet n) (hv : ∀ k i, 0 ≤ values V k i) :
    charge (placed w H (Share.split h.pos hp)) (values V) ≤
      convertUnits (w.numerator p V) := by
  let s := Share.split h.pos hp
  let f (k : Fin n) := ∑ i, mass w.weight * H i * values V k i
  have e : charge (placed w H s) (values V) = ∑ k, s.weights k * f k := by
    simp only [charge,placed,f,mul_sum,mul_assoc]
  have b (k : Fin n) : f k ≤ mass w.weight * real (w.price V k) := by
    simp only [f,mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (dot_bound w h.disjoint (V.atKey k) (hv k) h.le)
      (mass_pos h.pos).le
  rw [e,s.pay]
  have a := mul_le_mul_of_nonneg_left (b s.lo) s.pos
  have c := mul_le_mul_of_nonneg_left (b s.hi) (sub_nonneg.mpr s.cap)
  rw [← mul_assoc,show s.r * mass w.weight = mass p.amount from Share.part h.pos hp] at a
  rw [← mul_assoc,show (1-s.r) * mass w.weight = mass (w.weight-p.amount)
    from Share.rest h.pos hp] at c
  rw [Fast.Weights.numerator,convert_add,convert_mul,convert_mul,
    mul_comm (real _),mul_comm (real _)]
  exact add_le_add a c

theorem placed_paid (B : Book n) (m : ℤ)
    (V : Fast.Sheet n) (hv : ∀ k i, 0 ≤ values V k i) :
    Receipted (values V) (fun i => mass w.weight * H i) (mass w.weight * real m)
      (ledger (B.push w p m) - ledger B) (convertUnits (Book.cost V ⟨w,p,m*w.weight⟩)) := by
  let s := Share.split h.pos hp
  refine ⟨placed w H s,fun k i => mul_nonneg (s.nonneg k)
    (mul_nonneg (mass_pos h.pos).le (h.nn i)),placed_bound h hp B m,placed_sum w H s,?_⟩
  apply le_trans (placed_cost h hp V hv)
  rw [mul_comm (mass _),← convert_mul,← convert_add]
  apply convert_le
  exact sub_le_iff_le_add'.mp (le_max_right _ _)

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

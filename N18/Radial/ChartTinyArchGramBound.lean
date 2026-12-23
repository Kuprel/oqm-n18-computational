import N18.Radial.ChartTinyArchGram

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

open Finset
variable {K : Bank.Rates} {U : Cells} {D u : Values} {X : IntRows}

theorem supports (h : accepts U D u X = true) (hK : Fits U K) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) (i j : Axis) :
    (Rank.product X i j : ℝ) + K i j ≤
      (if i.1 = j.1 ∧ i.2.2 = j.2.2 then vector D i / 2 else 0) +
      vector u i * vector u j := by
  have v := of_decide_eq_true (every_ok ((Bool.and_eq_true ..).mp (every_ok h i)).2 j)
  have a (i j : Axis) : K i (face j) = K i j := by
    rcases j with ⟨a,b,c⟩
    cases b
    · exact hu i (a,false,c)
    rfl
  have e : K (face i) (face j) = K i j := by rw [a,hs,a,hs]
  change Rank.product X i j ≤ Rank.target U D u (face i) (face j) at v
  have g : (Rank.product X i j : ℝ) ≤ (Rank.target U D u (face i) (face j) : ℝ) :=
    Rat.cast_le.mpr v
  simp only [Rank.target,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,apply_ite ((↑) : ℚ → ℝ),
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,entry_face] at g
  rw [hK (face i) (face j),e] at g
  exact le_sub_iff_add_le.mp g

theorem positive (h : accepts U D u X = true) (i : Axis) :
    0 < vector D i ∧ 0 ≤ vector u i := by
  have a := of_decide_eq_true ((Bool.and_eq_true ..).mp (every_ok h i)).1
  simp only [entry_face] at a
  unfold vector
  exact_mod_cast a

theorem upper (h : accepts U D u X = true) (hK : Fits U K) (hu : Cap.symm K)
    (hs : ∀ i j, K i j = K j i) {m : Axis → ℝ} (hn : ∀ i, 0 ≤ m i)
    (hm : ∀ i, m (Cap.swap i) = m i) :
    quadratic K m ≤ (∑ i, vector D i * m i ^ 2) + (∑ i, vector u i * m i)^2 := by
  let G := fun i j => (Rank.product X i j : ℝ)
  have hg : quadratic K m ≤ ∑ i, ∑ j, (G i j + K i j) * m i * m j := by
    simp only [G,add_mul,sum_add_distrib,quadratic]
    exact le_add_of_nonneg_left (gram_nn X m)
  refine (hg.trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (supports h hK hu hs i j) (hn i)) (hn j))).trans_eq ?_
  simp only [add_mul,sum_add_distrib,face_balance _ m hm]
  congr 1
  rw [sq,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

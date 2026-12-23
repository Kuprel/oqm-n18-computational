import N18.Radial.ChartPeelBand

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


variable {Q : Scenario} {B : Tiny.Panel} {v : Axis → ℝ}
    {l u a o V : ℝ} {x : Table}

/-- Two necessary conditions for a point to survive trimming. The
second controls how much of a radial strip can contribute. -/
theorem surviving (hl : 0 ≤ l) (hx : x ∈ target Q B v l u)
    (ha : 0 < a)
    (cost : ∀ b, a ≤ Q.T.rate B.ring.C x.1.1 b Q.P Q.step)
    (shift : o ≤ Q.T.offset B.ring.C x.1.1 B.ring.b)
    (fee : bill mark v x ≤ V) :
    a * (2*o) ≤ V ∧ (B.strip Q.T).y x.1.1 ≤ V/a-o := by
  have hr := hx.2.1
  have p := Q.T.flat_le B.ring.C x.1.1 B.ring.b hr Q.P Q.nz ha.le cost
  have e₀ : x = Offers.tag B.ring.C.straight B.ring.b x.1.1 := B.sector.tag_eq Q.T hx.1
  rw [← Q.price hr,← e₀] at p
  have b := p.trans (hx.2.2.trans fee)
  have e : Q.T.radius B.ring.C x.1.1 = (B.strip Q.T).y x.1.1 :=
    B.sector.radius Q.T (hl.trans hx.1.2.1.1)
  rw [e] at b
  refine ⟨le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left shift (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_left _ _))
    ha.le) b,?_⟩
  rw [le_sub_iff_add_le,le_div_iff₀ ha,mul_comm]
  exact (mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl shift).trans (le_max_right _ _)) ha.le).trans b

def extent (l u a o V : ℝ) :=
  if V < a*(2*o) then l else max l (min u (V/a-o))

theorem extent_ge (l u a o V : ℝ) : l ≤ extent l u a o V := by
  unfold extent
  split
  · exact le_rfl
  exact le_max_left _ _

theorem band {h : Axis → ℝ} (hl : 0 ≤ l) (ha : 0 < a)
    (hn : ∀ i, 0 ≤ h i)
    (bounds : ∀ x ∈ target Q B v l u,
      (∀ b, a ≤ Q.T.rate B.ring.C x.1.1 b Q.P Q.step) ∧
      o ≤ Q.T.offset B.ring.C x.1.1 B.ring.b ∧ bill mark v x ≤ V ∧
      ∀ i, mark i x ≤ h i) :
    Charges (target Q B v l u)
      (fun i => h i * ((B.strip Q.T).weight * (extent l u a o V-l))) := by
  refine narrow Q B v (extent_ge _ _ _ _ _) hn ?_
  intro x hx
  obtain ⟨cost,shift,fee,features⟩ := bounds x hx
  obtain ⟨e,b⟩ := surviving hl hx ha cost shift fee
  refine ⟨⟨hx.1.2.1.1,?_⟩,features⟩
  rw [extent,if_neg e.not_gt]
  exact le_max_of_le_right (le_min hx.1.2.1.2 b)

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball

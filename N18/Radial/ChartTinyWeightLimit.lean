import N18.Radial.ChartTinyPrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


def capacity (k : KeyId) : ℚ :=
  if k = 1 then 1/25 else ((catalogue k).r-(catalogue k).l)/2

theorem slot_mass (i : Axis) {A : Set Table} :
    masses A i ≤ mean i.2 * (((catalogue i.1).r:ℝ)-(catalogue i.1).l)/2 := by
  have hb : band 0 1 = univ := Set.eq_univ_of_forall fun R => ⟨abs_nonneg _,zed_bound _⟩
  let k := catalogue i.1
  have e := slot_law_set i.2 0 1 (Hats.hat_cont k.l k.m k.r).measurable
  rw [hb,setIntegral_univ,setIntegral_univ,Hats.hat_mean (Lattice.hats i.1)] at e
  refine (setIntegral_le_integral (mark_int i) (ae_of_all _ (mark_nn i))).trans ?_
  rw [← setIntegral_univ,mark,feature,column_integral _ _
    (Node.component_int (node_valid _) _) MeasurableSet.univ,preimage_univ,setIntegral_univ]
  exact e.trans_le (le_of_eq (by ring))

theorem quota_bound {K : Rates} {d : Table → ℝ} {A : Set Table} (h : Obstruction K d A)
    (j : Slot) : Cap.twin (masses A) (1,j) ≤ mean j * (1/25) := by
  have hi : Integrable quota tableLaw := bill_int mark_int _
  have hm := (allowance_major j).integral (B := A)
    ((Cap.mid_int _).sub (hi.const_mul price)).integrableOn (ae_restrict_of_ae Mesh.almost)
  rw [integral_sub (Cap.mid_int _).integrableOn (hi.const_mul _).integrableOn,
    integral_const_mul,Cap.mid_total] at hm
  have he : (∫ x in A, quota x ∂tableLaw) ≤ 27/2000 :=
    (bill_integral mark_int _ A).trans_le (h.size_cut true)
  linarith only [hm,mul_le_mul_of_nonneg_left he (by unfold price; positivity : 0 ≤ price),
    price_le (1,j)]

theorem cap_ok {K : Rates} {d : Table → ℝ} {A : Set Table} (h : Obstruction K d A)
    (i : Axis) : Cap.twin (masses A) i ≤ Pole.spread capacity i := by
  rcases i with ⟨i,j⟩
  by_cases hi : i = 1
  · subst i
    simpa [Pole.spread,capacity] using quota_bound h j
  have a := slot_mass (A := A) (i,j)
  have b := slot_mass (A := A) (Cap.swap (i,j))
  simp only [Cap.twin,Cap.swap,Pole.spread,capacity,if_neg hi,Rat.cast_div,
    Rat.cast_sub,Rat.cast_ofNat,mean] at a b ⊢
  linarith only [a,b]

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

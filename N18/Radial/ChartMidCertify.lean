import N18.Radial.ChartMidQuadratures
import N18.Radial.ChartMidRadii
import N18.Radial.ChartMidInner

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chart.Lattice

theorem vector_unit : ∀ᵐ x ∂tableLaw, l1 (vector x) ≤ 4 := by
  filter_upwards [Mesh.almost] with x hx
  obtain ⟨i,hi⟩ := spans (x:=Hats.height x.1.1) ⟨hx.height.1,hx.height.2.le⟩
  have hm : (∑ j, Bank.hat j x.1.2 x.2 (Hats.height x.1.1)) = 1 := by
    have t := hat_sum x.1.2 x.2 i hi (fun _ => 1)
    simp only [one_mul,blend,mul_one,sub_add_cancel] at t
    exact t
  rw [l1,expand88]
  calc
    _ ≤ ∑ j, ∑ _ : Fin 4, Bank.hat j x.1.2 x.2 (Hats.height x.1.1) := by
      refine sum_le_sum fun j _ => sum_le_sum fun h _ => ?_
      have p : 0 ≤ Bank.hat j x.1.2 x.2 (Hats.height x.1.1) := by
        simp only [Bank.hat]
        split
        · exact (Hats.hat_range (hats j) _).1
        · exact le_rfl
      rw [vector_eq,abs_mul,abs_of_nonneg p]
      exact mul_le_of_le_one_right p (Real.abs_cos_le_one _)
    _ = 4 := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hm,mul_one]
      norm_num

theorem certify {S : Surface} {mass η loss l t R L ε δ margin : ℝ}
    {dual : Bool} {k m : ℕ} {F : Moment.Split 88 k m} {h : Table → ℝ}
    (hz : size dual mass ∈ Icc l t)
    (hq : F.q = qVec) (hs : ∀ i j, F.K i j = F.K j i)
    (hd : 0 ≤ δ) (hj : ∀ i j, |kernel S.r S.ps i j - F.K i j| ≤ δ)
    (he : 0 ≤ ε) (hk : ∀ i j, |F.K i j - model F.U F.D F.q F.l i j| ≤ ε)
    (hb : l1 F.b ≤ 16) (hr : Radius F.U F.b R L)
    (hi : Integrable h tableLaw) (hle : h ≤ᵐ[tableLaw] realize S.D)
    (hl : 1 - (∫ x, h x ∂tableLaw) ≤ loss)
    (left : F.Quadratures tableLaw vector h dual total loss l R margin)
    (right : F.Quadratures tableLaw vector h dual total loss t R margin)
    (paid : 384*δ + 512*ε + η ≤ margin) :
    S.Band mass η := by
  refine ⟨dual,k,m,F,h,loss,l,t,R,ε,δ,margin,hz,hq,hs,hd,hj,he,hk,hb,hr.valid,hi,
    hle,hl,?_,?_,paid⟩
  · rw [cut_total]
    exact left.valid vector_finite hi table_mass vector_unit
  · rw [cut_total]
    exact right.valid vector_finite hi table_mass vector_unit

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

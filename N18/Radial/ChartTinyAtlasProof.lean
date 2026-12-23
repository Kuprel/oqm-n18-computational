import N18.Radial.ChartTinyAtlas

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole

theorem green {Q : Scenario} (hs : strong Q) :
    ∀ᵐ x ∂tableLaw, 0 ≤ Q.residual debitRate x := by
  filter_upwards [Mesh.almost] with x hx
  rw [Scenario.residual,debit]
  by_cases he : primary x
  · obtain ⟨a,b⟩ := Prod.mk.inj he
    have e : x = northTag x.1.1 := by
      rcases x with ⟨⟨R,s⟩,p⟩
      change s = true at a
      change p = true at b
      rw [a,b]
      rfl
    have h := hs hx
    have k := mul_le_mul_of_nonneg_left (debit_north x.1.1) Q.T.bias.1
    rw [e]
    linarith only [h,k,(Q.T.xi_range x.1.1).1]
  rw [bill_partner debit_other he,mul_zero,sub_zero]
  exact Q.nonneg _

structure Job where
  G : Guide
  Γ : Grid
  n : ℕ
  p : Vector

def validate (D : Ball.Data) (U : Cells) (J : Job) :=
  full J.Γ && finish U J.p capacity (sweep U capacity J.n (batches J.G D J.Γ))

theorem close {Q : Scenario} {J : Job} {U : Cells} {K : Rates}
    (hv : validate Q.P.data U J = true)
    (h : J.G.Valid Q) (h₀ : strong Q) (hm : Measurable Q.f)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hu : Cap.symm K) (hb : bound K) (hf : Fits U K) {A : Set Table}
    (ha : Obstruction K Q.f A) : False := by
  obtain ⟨hc,ht⟩ := (Bool.and_eq_true ..).mp hv
  have g := survey h h₀ hc ha.meas
  have o := precharge ha hk hs hb h.1
  exact (g.sweep_ok o hu hf (cap_ok o) J.n).close ht o hu hk hs hf (debit_meas hm _ _)
    (Q.residual_int _) (ae_restrict_of_ae (green h₀)) (cap_ok o)

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

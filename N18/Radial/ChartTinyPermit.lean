import N18.Radial.ChartTinyWidths

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur Finset Bank N18.Interpolation.LabelLaw.Ball.Offers


namespace Tariff
variable (F : Tariff) {L c P z : ℝ}

def scale (hc : 0 ≤ c) : Tariff :=
  ⟨F.e,F.h,F.b,F.k,c*F.d,c*F.u,F.e0,F.k0,F.kb,mul_nonneg hc F.d0,mul_nonneg hc F.u0⟩

theorem total_scale (hc : 0 ≤ c) (y : ℝ) :
    (F.scale hc).total (c*y) = c^2*F.total y := by
  have h (z : ℝ) : max 0 (c*y-c*z) = c*max 0 (y-z) := by
    rw [mul_max_of_nonneg _ _ hc,mul_zero,mul_sub]
  simp only [total,scale,profileCost,twiceCost,h]
  ring

theorem dual_scale (hc : 0 < c) (g : F.Dual L (P/c) z) :
    (F.scale hc.le).Dual (c*L) P z := by
  intro n hn
  have hn' : n/c ∈ Icc 0 L := ⟨div_nonneg hn.1 hc.le,(div_le_iff₀ hc).mpr
    (by rw [mul_comm]; exact hn.2)⟩
  have h := mul_le_mul_of_nonneg_left (g _ hn') (sq_nonneg c)
  rw [mul_sub,← total_scale F hc.le,mul_div_cancel₀ _ hc.ne'] at h
  rw [show c^2*(2*(n/c)*(P/c)) = 2*n*P by field_simp,
    show c^2*(z*(P/c)^2) = z*P^2 by field_simp] at h
  exact h

end Tariff

namespace Lane
variable (B : Lane) {D : Set Table} {f : Table → ℝ} {u p q : Axis → ℝ} {c W z : ℝ}

def fee := Tariff.face B.ha.le B.margin_pos.le B.hd (B.hd.trans B.hu)

def portion (p : Axis → ℝ) (z : ℝ) (i : Axis) := B.S.weight*z*B.price p*B.h i

/-- Either a uniform inverse lower cost, or the restricted dual
coefficient obtained from the current partner price. -/
def Permit (u : Axis → ℝ) (W z : ℝ) : Prop :=
  0 ≤ z ∧ ((∃ E : ℝ, 0 < E ∧ 1 ≤ z*E ∧ B.fee.Lower W E) ∨
    (B.R = 0 ∧ (∀ i, ¬partner i → B.h i = 0) ∧
      (2*B.a*B.d < B.price u → 1/B.a - 2*B.d/B.price u ≤ z)))

theorem price_scale (c : ℝ) (u : Axis → ℝ) :
    B.price (fun i => c*u i) = c*B.price u := by
  rw [price,price,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem fee_le (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ Icc B.d B.u) (x : ℝ) :
    (B.fee.scale hc).value x ≤ net B.a B.R (c*t) x :=
  Tariff.face_le B.ha.le B.margin_pos.le (mul_nonneg hc B.hd)
    (mul_nonneg hc (B.hd.trans B.hu)) rfl _
    ⟨mul_le_mul_of_nonneg_left ht.1 hc,mul_le_mul_of_nonneg_left ht.2 hc⟩

theorem dual (hc : 0 < c) (permit : B.Permit u W z) (hq : Eligible (fun i => c*u i) q) :
    (B.fee.scale hc.le).Dual (c*W) (B.price q) z := by
  apply B.fee.dual_scale hc
  rcases permit with ⟨hz,⟨E,he,hz',low⟩|⟨hr,zero,hat⟩⟩
  · exact B.fee.dual_of_lower low he hz' _
  have cp : B.price q / c ≤ B.price u := by
    rw [div_le_iff₀ hc,mul_comm,← B.price_scale]
    exact hq.cap B.hh zero
  have em : B.margin = 2*B.a := by rw [margin,hr,sub_zero]
  have mk : min B.margin B.a = B.a :=
    min_eq_right (by rw [em]; linarith only [B.ha])
  rw [em] at mk
  intro n hn
  simp only [fee,Tariff.total,Tariff.face,profileCost,mk,em,zero_mul,zero_add,
    sub_self,add_zero]
  exact other_capped B.ha B.hd hn.1 hz cp hat

theorem rating (sub : D ⊆ B.sites f c) (cap : B.capped D c (c*W))
    (hc : 0 < c) (hp : ∀ i, 0 < p i) (hw : 0 ≤ W) (permit : B.Permit u W z) :
    Rating D f (fun i => c*u i) p (B.portion p z) := by
  have e : c*B.l ≤ c*B.l+c*W := le_add_of_nonneg_right (mul_nonneg hc.le hw)
  refine Rating.strip B.s B.b B.S (B.fee.scale hc.le) e hp B.hh permit.1 ?_ ?_
  · intro x hx
    obtain ⟨Y,hY,hθ,hy,h,t,ht,g⟩ := sub hx
    exact ⟨Y,B.to_band hY hθ hy cap hx,hY,h,(B.fee_le hc.le ht _).trans g⟩
  intro q hq
  rw [add_sub_cancel_left]
  exact B.dual hc permit hq

end Lane

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartMidMeridianPactInvoice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open Pact
open Quick

open Arch.Directed

def shadow (U : TinyNative.Cells) : Bank.Rates :=
  fun i j => if j.1.val < 9 then 0 else (U i j : ℝ)

theorem shadow_eq (U : TinyNative.Cells) (i : Axis) (x : Table) (hx : ¬primary x) :
    billAt (shadow U) i x = bill mark (fun j => (U i j:ℝ)) x := by
  rw [billAt_eq,bill]
  refine sum_congr rfl fun j _ => ?_
  rw [shadow]
  split
  · next e =>
    rw [mark_none (not_le.mpr e) hx,zero_mul,zero_mul]
  exact mul_comm _ _

theorem shadow_zero (U : TinyNative.Cells) (i : Axis) (x : Table) (hx : primary x) :
    billAt (shadow U) i x = 0 := by
  rw [billAt_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [shadow]
  split
  · exact zero_mul _
  next e => rw [mark_secondary (not_lt.mp e) hx,mul_zero]

variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {v : Axis → ℝ}
  {U : TinyNative.Cells} {i : Axis} {y : ℝ}

theorem partner_quote (ha : Obstruction K (Q.residual v) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (h : Major (sublevel (remaining Q.T) (Q.residual v) (Tiny.quote K (masses A)))
      (bill mark (fun j => (U i j:ℝ))) y) :
    Tiny.quote (shadow U) (masses A) i ≤ y := by
  have z : Major {x | primary x} (billAt (shadow U) i) 0 :=
    Major.none (fun x hx => (shadow_zero U i x hx).le)
  have e : Major (sublevel (remaining Q.T) (Q.residual v) (Tiny.quote K (masses A)))
      (billAt (shadow U) i) y := by
    obtain ⟨f,hf,hn,hm,hs⟩ := h
    exact ⟨f,hf,hn,fun x hx => (shadow_eq U i x hx.1.1).trans_le (hm x hx),hs⟩
  rw [← billAt_integral,← add_zero y]
  refine (e.union z).integral (billAt_integrable _ _).integrableOn ?_
  filter_upwards [ae_restrict_mem ha.meas,ae_restrict_of_ae Mesh.almost] with x hx hi
  by_cases hp : primary x
  · exact Or.inr hp
  exact Or.inl ⟨⟨hp,ho x hx,hi⟩,ha.active x hx⟩

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Bond
end
end N18.Interpolation.LabelLaw.Ball

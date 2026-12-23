import N18.Radial.ChartTinyArchCenterJoin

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
variable {D A : Set Table} {d d₀ : Table → ℝ} {bs : List Block} {w c : Values}
    {K : Bank.Rates} {U : Cells} {m : Rank.Model} {ss : List Rank.Segment}

theorem center_price
    (g : Cover d D bs) (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ t ∂tableLaw.restrict A, t ∈ D)
    (hc : ∀ i, 0 ≤ vector c i) (ha : Obstruction K d₀ A)
    (hr : ∀ i, 0 < vector (Reserve.charges c bs w) i)
    (hu : Cap.symm K) (hs : ∀ i j, K i j = K j i) (hf : Fits U K)
    (cert : Midpoint.certify U Pole.tariff m w (Reserve.charges c bs w)
      (Curve.tables bs w m.D c) ss = true) :
    quadratic K (Credit.residual (Cap.twin (masses A)) (vector c)) ≤
      2*(∫ x in A, d x ∂tableLaw) := by
  rw [Midpoint.certify] at cert
  simp only [Bool.and_eq_true] at cert
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := cert
  let n := Credit.residual (Cap.twin (masses A)) (vector c)
  let t := trace m A c
  have hn (i) : 0 ≤ n i := le_max_left ..
  have ht : 0 ≤ t := sum_nonneg fun i _ => mul_nonneg (positive h₀ i).2 (hn i)
  obtain ⟨l,s,x,h,xt,hl,hh,hp⟩ := midpoint_budget h₂ ht
  have price := limited_price g hw hd hi sub hc (fun i => (positive h₀ i).1)
    hr xt hl hh h₁ h
  dsimp only [TinyNative.Delta.Bound.passed] at h
  have hgood := of_decide_eq_true ((Bool.and_eq_true ..).mp h).2
  simp only [Rank.spends,Native.sum_eq,Rat.cast_sum] at hp
  refine (upper h₀ hf hu hs hn (symmetric (c := c) (A := A))).trans
    (le_trans ?_ (assigned_total g hw hd hi sub))
  exact combine_center xt (Rat.cast_nonneg.mpr hgood.1) rfl (costs ha hc) hp price

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

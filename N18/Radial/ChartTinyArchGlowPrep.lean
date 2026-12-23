import N18.Radial.ChartTinyArchGlowMark

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Glow
open TinyNative.Delta.Glint Fixed Fixed.Interval

open Arch.Directed

theorem glowPay {Q : Scenario} {g : Base} {U M : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup g Q.T) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hm : Cap.symm L) (hs : ∀ i j, L i j = L j i) (hn : ∀ i j, 0 ≤ L i j)
    (hf : Fits M L) (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ regular (omitted Q.T g P))
    (i : Axis) :
    Tiny.quote K (masses A) i ≤ person (Arch.Directed.prepare U (paidOut M g P) (lossesAll g P)) i := by
  rw [person_eq]
  split
  · rw [← billAt_integral]
    exact (glowLoss h hu ok i).integral (billAt_integrable K i).integrableOn sub
  have cov : Covered (fun _ => 0) A (losses Native.table g (corridors P)) :=
    ⟨_,omitted_cover h ok,sub⟩
  have larger : Tiny.quote K (masses A) i ≤ Tiny.quote L (masses A) i :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk i j) (masses_nn A j)
  refine larger.trans ?_
  rw [paidOut,quote_eq hm hs hf,← Cap.twin_quote hm]
  exact quote_mono hn cov.totals i

def initialPay (U M : Cells) (g : Base) (P : Route) :=
  Arch.Directed.prepare U (paidOut M g P) (lossesAll g P)

theorem deduct {Q : Scenario} {g : Base} {U M : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup g Q.T) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hm : Cap.symm L) (hs : ∀ i j, L i j = L j i) (hn : ∀ i j, 0 ≤ L i j)
    (hb : Cap.bound L) (hf : Fits M L) (hs' : ∀ i j, K i j = K j i)
    (hn' : ∀ i j, 0 ≤ K i j) (ha : Obstruction K Q.f A) :
    Obstruction K (net Q (initialPay U M g P)) (A \ omitted Q.T g P) := by
  let D := omitted Q.T g P
  have mh := ha.meas.diff (omitted_meas Q.T g P)
  have hD (x : Table) (hx : x ∈ A \ (A \ D)) : x ∈ D :=
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have hh (i j : Axis) (hi : partner i) (hj : partner j) : K i j = 0 :=
    le_antisymm (((hk i j).trans (hb i j hj)).trans_eq
      (by rw [Cap.elevation,if_neg (not_lt.mpr hi),mul_zero])) (hn' i j)
  refine ha.precharge hs' Q.integ mh Set.sdiff_subset (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hh (masses_secondary (ha.meas.diff mh)
      (fun x hx => omitted_partner (hD x hx)))
  exact glowPay (Q := Q) h ok hu hk hm hs hn hf (by
    filter_upwards [ae_restrict_mem (ha.meas.diff mh),ae_restrict_of_ae Mesh.almost]
      with x hx hi
    exact ⟨hD _ hx,hi⟩)


end Glow
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

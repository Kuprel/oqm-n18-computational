import N18.Radial.ChartTinyArchFundSplit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed
open Credit
open TinyNative.Delta.Reserve

theorem funded_finish {Q : Scenario} {p₀ : Pair} {A : Set Table} {K : Bank.Rates} {U : Cells}
    {bs : List Block} {z u : Values} {n : ℕ} {b : Values} {ss : List Rank.Segment}
    (g : Covered (net Q (p₀.funded (contract U u))) A bs)
    (hc : ∀ i, 0 ≤ vector u i) (cert : TinyNative.Delta.Upfront.valid U Pole.tariff u bs n z b ss = true)
    (ha : Obstruction K (net Q p₀) A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits U K) (hd : Measurable (net Q p₀)) : False := by
  obtain ⟨D,g,sub⟩ := g
  have hi := net_int Q p₀
  let v := Upfront.late (contract U u)
  let ys := bs.map (Reserve.adjust v)
  let w := Reserve.steps U u ys n z
  let r := Reserve.charges u ys w
  let m := TinyNative.Delta.Offset.candidate U w r b
  change (checkBlocks (bs.map (Reserve.adjust v)) &&
    (every (fun i => decide (0 < TinyNative.Delta.entry w i ∧ 0 < TinyNative.Delta.entry r i)) &&
    Midpoint.certify U Pole.tariff m w r (Curve.tables ys w m.D u) ss)) = true at cert
  simp only [Bool.and_eq_true] at cert
  obtain ⟨hb,hw,ok⟩ := cert
  have hp (i) : 0 < vector w i ∧ 0 < vector r i := by
    have a := of_decide_eq_true (every_ok hw i)
    simp only [entry_face] at a
    unfold vector
    exact_mod_cast a
  have ga : Cover (remainder (contract U u) (net Q p₀)) D ys := by
    rw [← Directed.funded_split]
    exact adjusted g hb
  refine (damaged ha hu hk hs h hi hc).not_ge
    (Column.center_price ga (fun i => (hp i).1) ?_ ?_ sub hc ha (fun i => (hp i).2) hu hs h ok)
  · exact hd.sub (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)
  exact hi.sub (bill_int mark_int _)


end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

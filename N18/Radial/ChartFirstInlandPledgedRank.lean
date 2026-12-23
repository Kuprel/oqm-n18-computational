import N18.Radial.ChartTinyArchPairDamage
import N18.Radial.ChartTinyArchFundFinish
import N18.Radial.ChartTinyArchFjordRows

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

theorem pledged_rank {Q : Scenario} {p₀ : Pair} {A : Set Table} {K M : Bank.Rates} {U V : Cells}
    {bs : List Block} {w b u : Values} {ss : List Rank.Segment}
    (g : Covered (net Q (p₀.funded (contract U u))) A bs)
    (hc : ∀ i, 0 ≤ vector u i) (cert :
      let v := Upfront.late (contract U u)
      let ys := bs.map (Reserve.adjust v)
      checkBlocks ys = true ∧ Midpoint.ready V Pole.tariff u ys w b ss = true)
    (ha : Obstruction K (net Q p₀) A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits V K)
    (mu : Cap.symm M) (ms : ∀ i j, M i j = M j i) (mf : Fits U M)
    (hle : ∀ i j, K i j ≤ M i j) (hd : Measurable (net Q p₀)) : False := by
  obtain ⟨D,g,sub⟩ := g
  have hi := net_int Q p₀
  let v := Upfront.late (contract U u)
  let ys := bs.map (Reserve.adjust v)
  let r := Reserve.charges u ys w
  let m := TinyNative.Delta.Offset.candidate V w r b
  change checkBlocks (bs.map (Reserve.adjust v)) = true ∧
    (every (fun i => decide (0 < TinyNative.Delta.entry w i ∧ 0 < TinyNative.Delta.entry r i)) &&
    Midpoint.certify V Pole.tariff m w r (Curve.tables ys w m.D u) ss) = true at cert
  obtain ⟨hb,g'⟩ := cert
  obtain ⟨hw,ok⟩ := (Bool.and_eq_true ..).mp g'
  have hp (i) : 0 < vector w i ∧ 0 < vector r i := by
    have a := of_decide_eq_true (every_ok hw i)
    simp only [entry_face] at a
    unfold vector
    exact_mod_cast a
  have ga : Cover (remainder (contract U u) (net Q p₀)) D ys := by
    rw [← Directed.funded_split]
    exact adjusted g hb
  refine (damaged_upper ha hu hk hs h mu ms mf hle hi hc).not_ge
    (Column.center_price ga (fun i => (hp i).1) ?_ ?_ sub hc ha (fun i => (hp i).2) hu hs h ok)
  · exact hd.sub (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)
  exact hi.sub (bill_int mark_int _)


end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

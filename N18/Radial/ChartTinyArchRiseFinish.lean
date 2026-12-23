import N18.Radial.ChartTinyArchRiseCenter
import N18.Radial.ChartTinyArchRiseSchur
import N18.Radial.ChartTinyArchRiseDamage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Floe Arch.Directed Credit
open First.Inland.Tack (Witness)

theorem finish {q : ℚ} (hq : 1 ≤ q) {Q : Scenario} {p₀ : Arch.Directed.Pair}
    {A : Set Table} {K : Bank.Rates} {U : Cells} {bs : List Block} {c : Values}
    (g : Seen q (net Q (p₀.funded (contract U (amplify q c)))) A bs)
    (hc : ∀ i, 0 ≤ vector c i)
    (ok : checkBlocks (bs.map (Reserve.adjust (Upfront.late (contract U c)))) = true)
    (cert : Witness U Pole.tariff c (bs.map (Reserve.adjust (Upfront.late (contract U c)))))
    (ha : Obstruction K (net Q p₀) A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits U K) (hd : Measurable (net Q p₀)) : False := by
  obtain ⟨D,g,sub⟩ := g
  let ys := bs.map (Reserve.adjust (Upfront.late (contract U c)))
  let d := remainder (contract U (amplify q c)) (net Q p₀)
  have hq' := zero_lt_one.trans_le hq
  have hi := net_int Q p₀
  have H : Cover (fees q d) D (lengthen q ys) := by
    unfold d ys
    rw [← funded hq',← lengthen_adjust]
    exact Credit.adjusted g (by rw [lengthen_adjust,ordered]; exact ok)
  have hm : Measurable (fees q d) :=
    (hd.sub (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)).div_const _
  have ht : Integrable (fees q d) tableLaw := (hi.sub (bill_int mark_int _)).div_const _
  apply (damaged hq' ha hu hk hs h hi hc).not_ge
  obtain ⟨w,test⟩ := cert
  let r := Reserve.charges c ys w
  rcases test with ⟨p,pin⟩|⟨b,ss,pin⟩
  · let t := create fun i => TinyNative.Delta.entry p i * TinyNative.Delta.entry r i
    have hv (i : Axis) : 0 < vector w i ∧ 0 < vector p i ∧ 0 < vector r i ∧
        vector (contract U t) i ≤ vector p i * vector w i := by
      unfold schurTest at pin
      have a := of_decide_eq_true (every_ok pin i)
      simp only [entry_face] at a
      unfold vector
      exact_mod_cast a
    have eq : vector t = fun i => vector p i * vector r i := by
      funext i
      simp only [t,vector,entry_create,entry_face,Rat.cast_mul]
    apply Rise.schur_price (w := w) (p := p) hq' H (fun i => (hv i).1) hm ht sub hc hk
      (fun i => (hv i).2.2.1) (fun i => (hv i).2.1) hs
    intro i
    rw [← eq,← quote_eq hu hs h t i]
    exact (hv i).2.2.2
  obtain ⟨hw,pass⟩ := (Bool.and_eq_true ..).mp pin
  have hp (i) : 0 < vector w i ∧ 0 < vector r i := by
    have a := of_decide_eq_true (every_ok hw i)
    simp only [entry_face] at a
    unfold vector
    exact_mod_cast a
  exact Rise.center_price hq H (fun i => (hp i).1) hm ht sub hc ha (fun i => (hp i).2) hu hs h pass

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

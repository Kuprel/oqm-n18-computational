import N18.Radial.ChartTinyArchDock

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


open Tiny.Arch
open Tiny.Pole N18.Radial.TinyNative.Delta

namespace Truss
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Floe Tiny.Arch.Directed Tiny.Arch.Credit
open First.Inland.Tack (Witness)

open Rise

theorem damaged {q : ℚ} (hq : 0 < q) {d : Table → ℝ} {A : Set Table} {c : Values} {U V : Cells}
    {K M : Bank.Rates} (ha : Obstruction K d A) (hu : Cap.symm K)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) (hf : Tiny.Pole.Fits V K)
    (mu : Cap.symm M) (ms : ∀ i j, M i j = M j i) (mf : Tiny.Pole.Fits U M)
    (hle : ∀ i j, K i j ≤ M i j)
    (hi : Integrable d tableLaw) (hc : ∀ i, 0 ≤ vector c i) :
    2*(∫ x in A, fees q (remainder (contract U (amplify q c)) d) x ∂tableLaw)/q <
      quadratic K (Tiny.Arch.Credit.residual (Rise.normalized q A) (vector c)) := by
  have h := damaged_upper ha hu hk hs hf mu ms mf hle hi (amplify_nonneg hq hc)
  rw [factor_quadratic hq] at h
  unfold fees
  have hp := (Rat.cast_pos.mpr hq : (0:ℝ) < q)
  rw [integral_div,← mul_div_assoc,div_lt_iff₀ hp,div_lt_iff₀ hp]
  linarith only [h]

theorem finish {q : ℚ} (hq : 1 ≤ q) {Q : Scenario} {p₀ : Tiny.Arch.Directed.Pair}
    {A : Set Table} {K M : Bank.Rates} {U V : Cells} {bs : List Block} {c : Values}
    (g : Seen q (Tiny.Arch.Directed.net Q (p₀.funded (contract U (amplify q c)))) A bs)
    (hc : ∀ i, 0 ≤ vector c i)
    (ok : checkBlocks (bs.map (Reserve.adjust (Upfront.late (contract U c)))) = true)
    (cert : Witness V Tiny.Pole.tariff c (bs.map (Reserve.adjust (Upfront.late (contract U c)))))
    (ha : Obstruction K (Tiny.Arch.Directed.net Q p₀) A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Tiny.Pole.Fits V K)
    (mu : Cap.symm M) (ms : ∀ i j, M i j = M j i) (mf : Tiny.Pole.Fits U M)
    (hle : ∀ i j, K i j ≤ M i j) (hd : Measurable (Tiny.Arch.Directed.net Q p₀)) : False := by
  obtain ⟨D,g,sub⟩ := g
  let ys := bs.map (Reserve.adjust (Upfront.late (contract U c)))
  let d := remainder (contract U (amplify q c)) (Tiny.Arch.Directed.net Q p₀)
  have hq' := zero_lt_one.trans_le hq
  have hi := net_int Q p₀
  have H : Cover (fees q d) D (lengthen q ys) := by
    unfold d ys
    rw [← funded hq',← lengthen_adjust]
    exact Tiny.Arch.Credit.adjusted g (by rw [lengthen_adjust,ordered]; exact ok)
  have hm : Measurable (fees q d) :=
    (hd.sub (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)).div_const _
  have ht : Integrable (fees q d) tableLaw := (hi.sub (bill_int mark_int _)).div_const _
  apply (damaged hq' ha hu hk hs h mu ms mf hle hi hc).not_ge
  obtain ⟨w,test⟩ := cert
  let r := Reserve.charges c ys w
  rcases test with ⟨p,pin⟩|⟨b,ss,pin⟩
  · let t := create fun i => TinyNative.Delta.entry p i * TinyNative.Delta.entry r i
    have hv (i : Axis) : 0 < vector w i ∧ 0 < vector p i ∧ 0 < vector r i ∧
        vector (contract V t) i ≤ vector p i * vector w i := by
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

end Truss
end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball

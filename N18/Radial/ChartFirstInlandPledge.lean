import N18.Radial.ChartTinyArchPairDamage
import N18.Radial.ChartTinyArchFundFinish
import N18.Radial.ChartTinyDeltaPaired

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

theorem pledged {Q : Scenario} {p₀ : Pair} {A : Set Table} {K M : Bank.Rates} {U V : Cells}
    {bs : List Block} {w p u : Values}
    (g : Covered (net Q (p₀.funded (contract U u))) A bs)
    (hc : ∀ i, 0 ≤ vector u i) (cert :
      let v := Upfront.late (contract U u)
      let ys := bs.map (Reserve.adjust v)
      let r := Reserve.charges u ys w
      checkBlocks ys = true ∧ schurTest V w p r = true)
    (ha : Obstruction K (net Q p₀) A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits V K)
    (mu : Cap.symm M) (ms : ∀ i j, M i j = M j i) (mf : Fits U M)
    (hle : ∀ i j, K i j ≤ M i j) (hd : Measurable (net Q p₀)) : False := by
  obtain ⟨D,g,sub⟩ := g
  have hi := net_int Q p₀
  let v := Upfront.late (contract U u)
  let ys := bs.map (Reserve.adjust v)
  let r := Reserve.charges u ys w
  let t := create fun i => TinyNative.Delta.entry p i * TinyNative.Delta.entry r i
  change checkBlocks (bs.map (Reserve.adjust v)) = true ∧ schurTest V w p r = true at cert
  obtain ⟨hb,cert⟩ := cert
  have hv (i : Axis) : 0 < vector w i ∧ 0 < vector p i ∧ 0 < vector r i ∧
      vector (contract V t) i ≤ vector p i * vector w i := by
    unfold schurTest at cert
    have a := of_decide_eq_true (every_ok cert i)
    simp only [entry_face] at a
    unfold vector
    exact_mod_cast a
  have ht : vector t = fun i => vector p i * vector r i := by
    funext i
    simp only [t,vector,entry_create,entry_face,Rat.cast_mul]
  have hw (i : Axis) := (hv i).1
  have hp (i : Axis) := (hv i).2.1
  have hr (i : Axis) := (hv i).2.2.1
  have ga : Cover (remainder (contract U u) (net Q p₀)) D ys := by
    rw [← funded_split]
    exact adjusted g hb
  refine clash (damaged_upper ha hu hk hs h mu ms mf hle hi hc) hk hs hw (symm w) hp hr ?_ ?_ ?_ sub ga.nonneg
    (fun i a hl => Credit.price ga hw hc i hl (hr i))
  · intro i
    rw [← ht,← quote_eq hu hs h t i]
    exact (hv i).2.2.2
  · exact hd.sub (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)
  exact hi.sub (bill_int mark_int _)

end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

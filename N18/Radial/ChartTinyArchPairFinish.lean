import N18.Radial.ChartTinyArchPairDamage
import N18.Radial.ChartTinyDeltaPaired

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

theorem pair_finish {Q : Scenario} {p₀ : Values} {A : Set Table} {K M : Bank.Rates} {U V : Cells}
    {bs : List Block} {z u : Values} {n : ℕ}
    (g : Covered (due Q (Split.early p₀ (contract U u))) A bs)
    (hc : ∀ i, 0 ≤ vector u i) (cert :
      let v := Split.late (contract U u)
      let ys := bs.map (Reserve.adjust v)
      let w := Reserve.steps U u ys n z
      let r := Reserve.charges u ys w
      checkBlocks ys = true ∧ schurTest V w (perron V w r) r = true)
    (ha : Obstruction K (due Q p₀) A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits V K)
    (mu : Cap.symm M) (ms : ∀ i j, M i j = M j i) (mf : Fits U M)
    (hle : ∀ i j, K i j ≤ M i j) (hd : Measurable (due Q p₀)) : False := by
  obtain ⟨D,g,sub⟩ := g
  have hi := due_int Q p₀
  let v := Split.late (contract U u)
  let ys := bs.map (Reserve.adjust v)
  let w := Reserve.steps U u ys n z
  let r := Reserve.charges u ys w
  let p := perron V w r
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
  have ga : Cover (remainder (contract U u) (due Q p₀)) D ys := by
    rw [← total_split]
    exact adjusted g hb
  refine clash (damaged_upper ha hu hk hs h mu ms mf hle hi hc) hk hs hw (symm w) hp hr ?_ ?_ ?_ sub ga.nonneg
    (fun i a hl => price ga hw hc i hl (hr i))
  · intro i
    rw [← ht,← quote_eq hu hs h t i]
    exact (hv i).2.2.2
  · exact hd.sub (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)
  exact hi.sub (bill_int mark_int _)

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

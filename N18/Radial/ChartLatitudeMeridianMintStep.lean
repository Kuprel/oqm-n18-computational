import N18.Radial.ChartLatitudeMeridianJointValid
import N18.Radial.ChartLatitudeMeridianMintInvoice
import N18.Radial.ChartMidMeridianAsideBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint
open Pole


theorem mint_priced {K : Bank.Rates} {A : Set Table} {f : Table → ℝ}
    {U : TinyNative.Cells} {m : Axis → ℚ}
    (ha : Obstruction K f A)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ)) (hm : ∀ i, masses A i ≤ (m i:ℝ)) :
    ∀ i, Tiny.quote K (masses A) i ≤ ((Mint.quote (Mint.board Pole.tariff U) m).get i:ℝ) := by
  intro i
  have h (b : Bool) (l : ℤ) : Tiny.quote K (masses A) i ≤
      (Mint.charge (Mint.board Pole.tariff U).base (Mint.funds m) i b l:ℝ) := by
    rw [show (Mint.board Pole.tariff U).base = Mint.prepare Pole.tariff U from rfl,
      Mint.charge_eq]
    exact offered_ok ha (hb i) hm b _
  simp only [Mint.quote]
  split
  · rw [Native.get_eq]
    exact h _ _
  · rw [Native.get_eq,Rat.cast_min]
    exact le_min (h _ _) (h _ _)

theorem mint_step_ok {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ} {s : Route.State}
    (h : Setup g Q.T) (k : Prepared r Q)
    (hv : d.valid = true) (he : Inside Q.T d.maxLeg)
    (hw : ∀ i, Tiny.partner i → w i = 0)
    (ha : Obstruction K (Q.residual (fun i => (w i:ℝ))) A)
    (ho : ∀ x ∈ A, x ∉ removed Q.T)
    (hu : ∀ x ∈ A, Interior x.1.1 → primary x → Q.T.xi x.1.1 ≤ d.u)
    (hb : ∀ i j, K i j ≤ (U i j:ℝ))
    (ok : Valid Q g r d w K A s) :
    Valid Q g r d w K A (PlainMint.step (Mint.board Pole.tariff U) (rat g.c.a) (rat g.c.b) w s) := by
  rw [Plan.valid,Bool.and_eq_true] at hv
  have hz : ∀ i, Tiny.partner i → (w i:ℝ) = 0 := by
    intro i hi
    rw [hw i hi,Rat.cast_zero]
  let m := s.bound.get
  let p := (Mint.quote (Mint.board Pole.tariff U) m).get
  let a := Aside.step s.aside p
  have hp := mint_priced ha hb ok.1
  have hm := Side.measured h k hv.2 he hz ok.2.2 hp
  let u := TinyNative.tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  have bound : ∀ i, masses A i ≤ (u.get i:ℝ) := by
    intro i
    rw [Native.get_eq, Vault.select]
    split
    · next e =>
      rw [Rat.cast_min]
      exact le_min (ok.1 i) (partner_bound ha ho hm i e)
    exact ok.1 i
  have hp' := mint_priced ha hb bound
  have hr := Main.measured h k hv.1 ok.2.1 hp'
  refine ⟨?_, Main.step_ok h k hv.1 ok.2.1 hp', Side.step_ok ok.2.2 hp⟩
  intro i
  unfold PlainMint.step
  dsimp only
  rw [Native.get_eq]
  have rd : ∀ x : ℚ, x ≤ Vault.round x := fun x => upMass_ge x
  refine le_trans ?_ (Rat.cast_le.mpr (rd _))
  rw [Vault.select]
  split
  · exact bound i
  · next e =>
    rw [Rat.cast_min]
    exact le_min (ok.1 i) (primary_bound ha ho hu hr i e)

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

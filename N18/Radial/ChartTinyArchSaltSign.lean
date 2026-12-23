import N18.Radial.ChartTinyArchSaltCost
import N18.Radial.ChartTinyArchFjordFixed

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Signed
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Arch.Orbit

theorem corners : ∀ k : Fin 22, k.val < 16 →
    (Native.table k).s = true ∧ Salt.bound (Native.table k).b (Native.table k).l ≤ Salt.shift k := by
  decide +kernel

theorem antitone (b : Bool) {x y : ℚ} (h : x ≤ y) : Salt.bound b y ≤ Salt.bound b x := by
  unfold Salt.bound
  split_ifs <;> norm_num <;> linarith

theorem fixed_sign {g : Base} {T : Tilt} {B : Panel} {l u : ℚ} {x : Table}
    (h : Setup g T) (hb : B.good) (hl : l < u) (hx : x ∈ regular (piece T B l u))
    (he : Salt.held (sweepAt g (directions B) l u) (directions B) = true) : sheltered x := by
  refine ⟨hx.2,?_⟩
  intro k hk hw
  have hp : 0 < Bank.hat k B.ring.C.straight B.ring.b (Hats.height x.1.1) := by
    rw [B.sector.tag_eq _ hx.1.1] at hw
    exact hw
  have hm := hp.trans_le ((billed_ok h hb (piece_sub hl hx)).2 k)
  rw [billable,Position.roof,TinyNative.Delta.crest] at hm
  split at hm
  · next a =>
    obtain ⟨e,f,_⟩ := a
    obtain ⟨i,j⟩ := Prod.mk.inj e
    obtain ⟨s,t⟩ := corners k hk
    simp only [Salt.held,i,s,Bool.not_true,Bool.false_or,decide_eq_true_eq] at he
    have hle := (antitone (directions B).b f).trans (j.symm ▸ t)
    exact ((projected h B l u).longitude (sight h hb hx.1.1)).2.trans
      (Rat.cast_le.mpr (he.trans hle))
  simp at hm

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

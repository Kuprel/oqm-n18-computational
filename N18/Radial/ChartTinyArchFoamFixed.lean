import N18.Radial.ChartTinyArchFoamCost

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Skewed
open Arch.Orbit

theorem corners : ∀ k : Fin 22, Foam.upperKey k ∨ Foam.lowerKey k →
    (Native.table k).s = true ∧ Foam.cut (Native.table k).b ≤ (Native.table k).l := by
  unfold Foam.upperKey Foam.lowerKey
  decide +kernel

theorem fixed_sign {v : ℚ} {g : Base} {T : Tilt} {B : Panel} {l u : ℚ} {x : Table}
    (h : Setup g T) (hb : B.good) (hl : l < u) (hx : x ∈ regular (piece T B l u))
    (he : Foam.fixed v g (directions B) l u = true) : sheltered v x := by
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
    have height : Foam.cut (directions B).b ≤ rat (sweepAt g (directions B) l u).z.b := by
      rw [j]
      exact t.trans f
    simp only [Foam.fixed,i,s,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at he
    have ht := he.resolve_left height.not_gt
    have r := (Rat.cast_le (K := ℝ)).mpr ht
    rw [Rat.cast_neg] at r
    exact (Rat.cast_le.mpr (amount_mono v f)).trans
      (le_neg.mpr (((projected h B l u).longitude (sight h hb hx.1.1)).2.trans r))
  simp at hm

end Skewed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

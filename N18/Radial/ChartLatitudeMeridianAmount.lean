import N18.Radial.ChartLatitudeMeridianPanel
import N18.Radial.ChartTinyFocusAverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

namespace LatitudeBand
open Arch

def amount (g : Base) (B : Panel) (l u a : ℚ) (i : Axis) :=
  Shifted.mean (Arch.Directed.pane g B l u)
    (Shifted.moments (positionAt g B l u) (directions B).a g.ik (max l a-l)) i

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
  {B : Panel} {l u : ℚ} {A : Set Table}

theorem fixed_mean (h : Setup g Q.T) (hb : B.good)
    (hn : (directions B).north = true) (a : ℚ)
    (ha : ∀ x ∈ A, x ∈ (panel Q.T B l u).cut 1 ∧ B.ring.y Q.T x.1.1 ≤ (a:ℝ)) (i : Axis) :
    Major A (mark i) (amount g B l u a i:ℝ) := by
  by_cases hx : A.Nonempty
  · obtain ⟨x,hx⟩ := hx
    have hw : g.ik.interval.Holds Q.T.k⁻¹ :=
      (projected h B l u).ik.symm ▸ (sight h hb (ha x hx).1.1.1).ik
    have hw' : g.ik.interval.Holds (B.strip Q.T).k⁻¹ := hw
    have hc : Calibrated (directions B).a (B.strip Q.T).α (B.strip Q.T).β := calibrated hb
    have hz : (l:ℝ) ≤ ((max l a:ℚ):ℝ) := Rat.cast_le.mpr (le_max_left ..)
    refine major_mean true true (B.strip Q.T) (G:=positionAt g B l u)
      (P:=Arch.Directed.pane g B l u) hz (Rat.cast_sub ..).symm hw' hc i ?_
    intro x hx
    obtain ⟨hs,hm⟩ := ha x hx
    have hd := sight h hb hs.1.1
    have he := projected h B l u
    have hf : (positionAt g B l u).f.interval.Holds (rect Q.T.rot x.1.1).1 :=
      he.f.symm ▸ hd.r
    have hk : (positionAt g B l u).z.interval.Holds (Hats.height x.1.1) :=
      he.z.symm ▸ hd.z
    refine ⟨x.1.1,?_,?_,hs.1.2,pane_ok h hb hn hs,hf,hk⟩
    · exact ⟨⟨hs.1.1.2.1.1,hm.trans (Rat.cast_le.mpr (le_max_right ..))⟩,hs.1.1.2.2⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((north_iff B).mp hn)
    exact (B.sector.tag_eq _ hs.1.1).trans
      (by change tag B.ring.C.straight B.ring.b _ = _; rw [h₁,h₂])

  refine Major.widen (Major.none (fun _ h₀ => (hx ⟨_,h₀⟩).elim)) ?_
  rw [Rat.cast_nonneg,amount,Shifted.mean,Shifted.radial]
  exact mul_nonneg (le_max_left ..) (Arch.amount_nn ..)

end LatitudeBand


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

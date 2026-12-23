import N18.Radial.ChartTinyArchDue

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def Ordered (b : Block) := 0 ≤ b.low ∧ b.low ≤ b.high

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p : Values}

theorem good_beam (h : Setup g Q.T) (hb : B.good) (hl : l < u)
    {L : Beam} (hL : Ordered (L.block (meters g B l u) l u))
    (hd : ∀ x ∈ (panel Q.T B l u).cut 1, beam L (B.ring.y Q.T x.1.1) ≤ due Q p x) :
    (panel Q.T B l u).Good (due Q p) (L.block (meters g B l u) l u) := by
  refine panel_good h hb hl hL.1 hL.2 ?_
  intro x hx
  exact (beam_line L hl (B.ring.y Q.T x.1.1)).trans_le (hd x hx)

theorem north_cover (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hp : Grounded p) (h₀ : 0 ≤ l) (hl : l < u)
    (hv : Ordered (assess Native.table r g p (directions B) l u)) :
    Cover (due Q p) ((panel Q.T B l u).cut 1)
      [assess Native.table r g p (directions B) l u] := by
  have hL : (panel Q.T B l u).Good (due Q p) (assess Native.table r g p (directions B) l u) :=
    good_beam h hb hl hv (fun _ hx => north_due h k hb hn hp h₀ hx)
  simpa only [show (assess Native.table r g p (directions B) l u).frac = 1 by rfl,Rat.cast_one]
    using hL.solo

theorem zero_cover (h : Setup g Q.T) (hb : B.good) (hl : l < u) :
    Cover (fun _ => 0) ((panel Q.T B l u).cut 1) [⟨meters g B l u,0,0,1⟩] := by
  have hz := panel_good h hb hl (a := 0) (b := 0) le_rfl le_rfl (d := fun _ => 0)
    (by simp [line])
  simpa only [Rat.cast_one] using hz.solo

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchVaneLedger
import N18.Radial.ChartTinyDeltaRetain

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed
variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p : Pair}

theorem good_beam (h : Setup g Q.T) (hb : B.good) (hl : l < u)
    {L : Beam} (hL : Ordered (L.block (meters g B l u) l u))
    (hd : ∀ x ∈ (panel Q.T B l u).cut 1, beam L (B.ring.y Q.T x.1.1) ≤ net Q p x) :
    (panel Q.T B l u).Good (net Q p) (L.block (meters g B l u) l u) := by
  refine panel_good h hb hl hL.1 hL.2 ?_
  intro x hx
  exact (beam_line L hl (B.ring.y Q.T x.1.1)).trans_le (hd x hx)

theorem north_cover (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hp : p.check = true) (h₀ : 0 ≤ l) (hl : l < u)
    (hv : Ordered (assess Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u)) :
    Cover (net Q p) ((panel Q.T B l u).cut 1)
      [assess Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u] := by
  let y := Vane.longitude (positionAt g B l u)
  have hg := (rate_ok hp y).1
  have hL : (panel Q.T B l u).Good (net Q p) (assess Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u) :=
    good_beam h hb hl hv (fun _ hx => (north_due h k hb hn hg h₀ hx).trans
      (net_lower (y := y) ((projected h B l u).longitude (sight h hb hx.1.1)) Q p))
  simpa only [show (assess Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u).frac = 1 by rfl,Rat.cast_one]
    using hL.solo


end Directed
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

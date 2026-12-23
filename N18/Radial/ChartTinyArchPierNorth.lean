import N18.Radial.ChartTinyArchPierModel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Berth
open Arch.Directed Arch.Light
variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p : Arch.Directed.Pair}

theorem north_active (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hp : p.check = true) (h₀ : 0 ≤ l) (hl : l < u)
    (hv : Ordered (Lumen.replace g (directions B) l u (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u))) :
    Cover (Arch.Directed.net Q p) ((panel Q.T B l u).cut 1)
      [Lumen.replace g (directions B) l u (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u)] := by
  let y := Vane.longitude (positionAt g B l u)
  have hg := (rate_ok hp y).1
  have hL : (panel Q.T B l u).Good (Arch.Directed.net Q p) (Lumen.replace g (directions B) l u (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u)) :=
    adjust_active h hb hl hv (fun _ hx => (north_due h k hb hn hg h₀ hx).trans
      (net_lower (y := y) ((projected h B l u).longitude (sight h hb hx.1.1)) Q p))
  simpa only [show (Lumen.replace g (directions B) l u (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u)).frac = 1 by rfl,Rat.cast_one]
    using hL.solo

end Berth
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchFjordBeam

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed Arch.Light
variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {p p' : Arch.Directed.Pair}

def evaluate (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base) (p : Values)
    (b : BandData) (l u : Rat) : Block :=
  let P := sweepAt g b l u
  let z := rat P.z.a
  let e := P.mask D g b l u
  let v := Berth.settle D e p z
  let L := Fjord.north l u z (rat P.z.b) (Fjord.stretch g) (basic g)
    (lead r g b l u) (follow r g b l u) v
  L.block e l u

theorem north_active (h : Setup g Q.T) {q : ℚ} (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north = true) (hp : p.check = true) (h₀ : 0 ≤ l) (hl : l < u)
    (hv : Ordered (Lumen.replace g (directions B) l u (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u))) :
    Cover (Arch.Directed.net Q p') ((panel Q.T B l u).cut 1)
      [Lumen.replace g (directions B) l u (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u)] := by
  let y := Vane.longitude (positionAt g B l u)
  have hg := (rate_ok hp y).1
  have hL : (panel Q.T B l u).Good (Arch.Directed.net Q p') (Lumen.replace g (directions B) l u (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u)) :=
    adjust_active h hb hl hv (fun _ hx => (Floe.north_due h d k hb hn hg h₀ hx).trans
      (lower (y := y) d.pos.le hd ((projected h B l u).longitude (sight h hb hx.1.1)) Q))
  simpa only [show (Lumen.replace g (directions B) l u (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g B l u))) (directions B) l u)).frac = 1 by rfl,Rat.cast_one]
    using hL.solo

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

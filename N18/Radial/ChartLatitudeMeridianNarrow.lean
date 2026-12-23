import N18.Radial.ChartLatitudeMeridianIntegerLimit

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

namespace Grid
open Pole

def coupon (g : Base) (p w : Axis → ℚ) :=
  Balance.pair p w (rat g.c.a) (rat g.c.b)

def stamp (g : Base) (r : TinyNative.Delta.Rates) (z : Plot) :=
  Balance.pack Native.table (make g r z)

theorem narrow {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {z : Plot}
    (h : Setup g Q.T) (k : Prepared r Q) (hb : z.b.good)
    (hn : (directions z.b).north = true) (hl : 0 ≤ z.l)
    {x : Table} (hx : x ∈ patch Q.T z) {v w : Axis → ℚ}
    (hp : Q.residual (fun i => (w i:ℝ)) x ≤ bill mark (fun i => (v i:ℝ)) x) :
    z.b.ring.y Q.T x.1.1 ≤
      (Balance.ceiling (coupon g v w) (stamp g r z):ℝ) := by
  let B := prepare g r z.b z.l z.u
  have hs : normalized B.P :=
    ⟨Details.down_rat (positionAt g z.b z.l z.u).angle.a,
      Details.down_rat (positionAt g z.b z.l z.u).angle.b⟩
  have hd := billed h k hb hn hl hx hp
  have ha : 0 ≤ B.a := toll_nn r g (directions z.b) z.l z.u (directions z.b).flag
  have hf : 0 ≤ B.b := toll_nn r g (directions z.b) z.l z.u (!(directions z.b).flag)
  have paid := integer_limit hd (pane_ok h hb hn hx) hx.1.2 hs
    (hold_rat (a:=g.c) h.1) ha hx.1.1.2.1.2
  rw [Balance.ceiling,Rat.cast_min]
  exact le_min (paid 0 le_rfl hf) (paid (max 0 (min B.b (Meridian.slope B)))
    (le_max_left ..) (max_le hf (min_le_left ..)))

theorem extra_charge (z : Balance.Cell) (v : Meter.Grid) (a : Balance.Pair) (i : Axis) :
    rat (v.get i) + bounded z.info (Balance.ceiling a z) i ≤
      rat ((Balance.add a v z).get i) := by
  simp only [Balance.add]
  split
  next e => simp [bounded_eq,zero z.info e]
  exact credit _ _ _ _

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

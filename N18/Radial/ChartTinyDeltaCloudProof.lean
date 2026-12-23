import N18.Radial.ChartTinyDeltaBreezeProof
import N18.Radial.ChartTinyDeltaCloud
import N18.Radial.ChartMidSkyProof

namespace N18.Radial.TinyNative.Delta


namespace Cloud
open N18.Radial.TinyNative.Delta.Directed Quick N18.Interpolation.LabelLaw.Ball.Chart.Tiny

theorem fixed_eq (s : ℚ) (g : Base) (y : Parcel) :
    fixed s (Sky.tile g y) = Foam.fixed s g y.b y.l y.u := by
  by_cases h : y.b.north <;>
    simp only [fixed,Foam.fixed,Sky.tile,h,Bool.false_eq_true,↓reduceIte,sweepAt] <;> rfl

theorem stock_eq (s : ℚ) (d : Desk) (p : Pair) (ts : List Parcel) :
    stock (rows s d p (Sky.board d.frame ts)) = Lumen.stock d p ts := by
  rw [← Sky.finish_eq]
  simp only [stock,rows,Sky.finish,List.flatMap_map]

theorem tested_eq (s : ℚ) (d : Desk) (p : Pair) (ts : List Parcel) (zs : List Clip) :
    tested d (rows s d p (Sky.board d.frame ts)) zs = Foam.tested s d ts p zs := by
  simp only [tested,rows,Sky.board,List.all_map,Function.comp_def,
    fixed_eq,Sky.retain_eq,Breeze.retain_eq,Foam.tested]
  rfl

theorem check_eq (s : ℚ) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :
    check s x a j n qs = Foam.check s x a j n qs := by
  simp only [check,Foam.check,Sky.prepare_eq,stock_eq,tested_eq]

end Cloud

end N18.Radial.TinyNative.Delta

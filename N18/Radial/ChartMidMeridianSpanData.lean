import N18.Radial.ChartMidMeridianSpan
import N18.Radial.ChartMidMeridianTableProof

namespace N18.Radial.TinyNative.Delta.Meridian.Span
open Shifted Quick N18.Radial.Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (stash_eq)

theorem pane_eq (D : Key → Node) (B : Cell) (P : Position) :
    pane (Outline.family D) B.p.b P = Shifted.pane D B P := by
  simp only [pane,Outline.line_eq,Outline.sample_eq,Shifted.pane,stash_eq,make,collect,Position.roof]

theorem slope_eq (p : TinyNative.Slopes) (k : Kind) (s : Scan) (u e z : Word) :
    slope p k s u e z = Forge.read p k s z u e := by
  cases h : k.straight <;> simp only [slope,Forge.read,h,Bool.false_eq_true,↓reduceIte]

theorem cue_eq (r : Rates) (d : Forge.Settings) (k : Kind) (x e z : Word) :
    cue r d k x e z = Forge.mix r d k x z e := by
  simp only [cue,slope_eq,Forge.mix]

theorem charge_eq (g : Base) (r : Rates) (B : Cell) (P : Position) :
    charge g r (Forge.sheets r g)
      (cue r (Forge.settings r g B.a) B.p.b.k P.f (P.e.flip B.a)) B P =
      Shifted.charge B g r P := by
  simp only [charge,cue_eq,Forge.mix_eq,Forge.quote_eq,Shifted.charge,
    Cell.opposite,Cell.rate,Shifted.den]

end N18.Radial.TinyNative.Delta.Meridian.Span

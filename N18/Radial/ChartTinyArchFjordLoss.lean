import N18.Radial.ChartTinyArchFjordCover

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Quick Arch.Directed

def panels (D : TinyNative.Key → TinyNative.Node) (g : Base) (ts : List Parcel) :=
  (Fjord.board g ts).flatMap (Fjord.loss (Fjord.stretch g) (Outline.family D) g)

def lossesAll (g : Base) (P : Route) :=
  panels Native.table g ((corridors P).flatMap Corridor.parcels)

def loss (g : Base) (B : Panel) (l u : ℚ) :=
  let f := splitY g (directions B) l u
  if l < f then [glazed g B l f] else []

theorem choose_loss (g : Base) (B : Panel) (l u f : ℚ) :
    Sky.sheet (Outline.family Native.table) g (directions B) l f
      (if f = u then sweepAt g (directions B) l (Fjord.stretch g*u)
      else sweepAt g (directions B) l (Fjord.stretch g*f)) = glazed g B l f := by
  by_cases e : f = u
  · subst f
    simp only [↓reduceIte,Sky.sheet,Sky.caps_eq Native.table g (directions B) l (Fjord.stretch g*u),
      glazed,plain,positionAt,meters,exposure]
    rfl
  simp only [e,↓reduceIte,Sky.sheet,Sky.caps_eq Native.table g (directions B) l (Fjord.stretch g*f),
    glazed,plain,positionAt,meters,exposure]
  rfl

theorem loss_eq (g : Base) (y : Plot) :
    Fjord.loss (Fjord.stretch g) (Outline.family Native.table) g
      (Fjord.tile (Fjord.stretch g) g (parcel y)) = loss g y.b y.l y.u := by
  have hp : project g (directions y.b).a.lon ((directions y.b).shift y.l (Fjord.stretch g*y.u)) =
      sweepAt g (directions y.b) y.l (Fjord.stretch g*y.u) := rfl
  by_cases h : (directions y.b).north
  · simp only [Fjord.tile,parcel,h,↓reduceIte,Sky.tile,Fjord.loss,loss,splitY,lt_self_iff_false]
  simp only [Fjord.tile,parcel,h,Bool.false_eq_true,↓reduceIte,Fjord.loss,loss,splitY,ridge,hp,choose_loss]

theorem front_eq (x : TinyNative.Delta.Directed.Wind) (ts : List Parcel) :
    Fjord.front x (Fjord.board x.desk.frame ts) =
      Shade.prepared x.raw (panels x.desk.nodes x.desk.frame ts) := by
  rw [← Shade.prepare_eq]
  simp only [Fjord.front,Port.prepare,Port.choose,Port.quote_eq,Shade.prepare,Shade.choose,panels]

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

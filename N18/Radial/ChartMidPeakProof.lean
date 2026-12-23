import N18.Radial.ChartMidPeak
import N18.Radial.ChartMidArcs

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (at4 save4 save2)

namespace Shelf

def toSpan (p : Peak) : Span := ⟨p.lo,p.hi⟩

theorem toSpan_join (p q : Peak) :
    toSpan (p.join q) = (toSpan p).join (toSpan q) := rfl

theorem scan_eq (R : Raster) (a s : Bool) (l r : ℤ) (j n : ℕ) :
    toSpan (Peak.scan R a s l r j n) =
      Span.scan (fun i =>
        let q := R.read a i
        (Span.pt (Cosine.eval q s l)).join (Span.pt (Cosine.eval q s r))) j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Peak.scan,Span.scan,toSpan_join,ih]
    rfl

structure Field where
  first : ℕ
  size : ℕ

def sectionRange (R : Raster) (I : Span) : Field :=
  let j := firstRay R.key I
  ⟨j,max 1 (lastRay R.key I - j)⟩

def ringBound (R : Raster) (x : Arc) (D : Field) (s a : Bool) :=
  let p := Peak.scan R a s x.left.sin x.right.sin D.first D.size
  ((toSpan p).pad 69000).pad buffer

theorem ring_eq (R : Raster) (E : Edges) (s a : Bool) :
    ringBound R (arc E.a E.b) (sectionRange R (E.projected (R.axis.get a))) s a =
      R.rays.bounds E s a := by
  simp only [ringBound,scan_eq]
  rfl

def projectionPair (R : Raster) (x y : Arc) := save2 fun a => projection (R.axis.get a) x y

def limits (R : Raster) (x : Arc) (D : Fast.Two Field) (p : Fast.Pair) (c : Choice) :=
  let b := fun a =>
    if c a then
      let h := ringBound R x (D.get a) p.1 a
      if p.2 then h else h.neg
    else Span.pt 0
  (b true).add (b false)

def limitsFor (R : Raster) (x y : Arc) :=
  let b := projectionPair R x y
  save2 fun a => sectionRange R (b.get a)

theorem limit_eq (R : Raster) (i : Fin 13) (E : Edges) (p : Fast.Pair) (c : Choice) :
    limits R (arc E.a E.b) (limitsFor R (arc E.a E.b) (arc E.c E.d)) p c =
      R.rays.levels E ((layer i p).branch c) := by
  simp only [limits,limitsFor,projectionPair,Fast.save2_ok,projection_eq,ring_eq]
  rfl

def joined (J : Guide) (U : Focus) (x y : Arc) :=
  let c := at4 (faceChoices U x y)
  let t := take U x y (tickets J c)
  let f := limitsFor U.field x y
  save4 fun p =>
    let h := limits U.field x f p (c p)
    Summary.mk (at4 t p) h.low h.high

theorem joined_eq (J : Guide) (U : Focus) (i : Fin 13) (E : Edges) :
    joined J U (arc E.a E.b) (arc E.c E.d) = four J U i E := by
  simp only [joined,take_eq,choices_eq,limit_eq _ i,four]

end Shelf

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

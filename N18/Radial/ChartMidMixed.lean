import N18.Radial.ChartMidFields
import N18.Radial.ChartMidOffer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Site
open Box Real

variable (w : Site)

def cQ := (w.bias:ℚ)/1000000
def tQ := (w.tilt:ℚ)/1000000
def dQ : ℚ := if w.outer then 7/100 else 3/50
def rQ := w.cQ / w.dQ

def signQ (a : Bool) : ℚ := if a then 1 else -1

def axialQ (a : Bool) := (w.cQ + signQ a*w.tQ)/(1 + signQ a*w.cQ*w.tQ)
def weightQ (a : Bool) := w.rQ * (1 + signQ a*w.dQ*w.tQ)

@[simp] theorem cQ_cast : (w.cQ:ℝ) = w.c := by simp [cQ,c,Mesh.rad]
@[simp] theorem tQ_cast : (w.tQ:ℝ) = w.t := by simp [tQ,t,Mesh.rad]
@[simp] theorem dQ_cast : (w.dQ:ℝ) = w.d := by cases h : w.outer <;> simp [dQ,d,endpoint,h]
@[simp] theorem rQ_cast : (w.rQ:ℝ) = w.r := by simp [rQ,r]
@[simp] theorem signQ_cast (a : Bool) : (signQ a:ℝ) = N18.sign a := by cases a <;> simp [signQ,N18.sign]
@[simp] theorem axialQ_cast (a : Bool) : (w.axialQ a:ℝ) = axial w.c w.t a := by
  simp [axialQ,axial]
@[simp] theorem weightQ_cast (a : Bool) : (w.weightQ a:ℝ) = w.weight a := by
  simp [weightQ,weight]

def portion (v : Three) (u : ℚ) (lat : Bool) :=
  if lat then v.lat else Power.add v.base (Power.scale u v.axis)

def polys (a : Bool) : Cosine.Family := fun s b =>
  let l := Three.ofData (startData w.pole) s
  let r := Three.ofData (endData w.outer) s
  Power.add (Power.scale (1-w.rQ) (portion l (w.axialQ a) b))
    (Power.scale (w.weightQ a) (portion r (w.axialQ a) b))

def family (a : Bool) : Cosine.Family :=
  fun s b => Cosine.expand (w.polys a s b)

theorem field_eq (a s : Bool) (x y t : ℝ) (h : cos t = coord w.c w.t a x y) :
    Cosine.field (w.family a) s t (sin x) = w.offer s a x y := by
  rw [offer_eq]
  simp only [Cosine.field,family,Cosine.expanded,h,polys,portion,if_true,Bool.false_eq_true,
    if_false,Power.val_add,Power.val_scale,Rat.cast_sub,Rat.cast_one,
    axialQ_cast,rQ_cast,weightQ_cast,Three.eval]
  ring

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh Real Threshold

def channel (S : N18.Interpolation.LabelLaw.Shape) (s : Bool) (c t : ℝ) (a : Bool) (α φ : ℝ) :=
  let x := coord c t a α φ
  let z := sin α
  let u := axial c t a
  if s then S.R x - (u*S.U x+(z-u*x)*S.V x) else S.K x + z*S.L x

def raw (S T : N18.Interpolation.LabelLaw.Shape) (s : Bool) (d r c t : ℝ) (a : Bool) (α φ : ℝ) :=
  (1-r)*channel S s c t a α φ + r*(1 + sign a*d*t)*channel T s c t a α φ

def density (S T : N18.Interpolation.LabelLaw.Shape) (s b : Bool) (d r c t α φ : ℝ) :=
  max 0 (sign b * raw S T s d r c t true α φ) +
  max 0 (sign b * raw S T s d r c t false α φ)

variable {p t : ℝ} (hp : 1/2 ≤ p) (h' : p < 1) (ht : t ∈ Icc (0:ℝ) 1)
    {R : Frame} (hR : Interior R)

include hR in
theorem prepare (P : Direction → Profile) (s a : Bool) :
    (preparation P).density (tilt t ht) (conditional hp h' (tilt t ht) a) (R,s) =
      2*channel (P (tilt t ht)).shape s (bias p) t a (latitude R) (longitude R) := by
  change fields capAxis (fun u => (P u).shape) _ _ _ = _
  cases s <;> simp only [fields,channel,N18.Interpolation.LabelLaw.Shape.first,N18.Interpolation.LabelLaw.Shape.second,projection hp h' ht hR,
    cap_height,latitude_eq,Hats.height,(components hp h' ht a).1,Bool.false_eq_true,if_false,if_true]

include hR in
theorem formula (P Q : Direction → Profile) (q r : ℝ) (s a : Bool) :
    mixedPrep hp h' (preparation P) (preparation Q) (1/2) q r (tilt t ht) a (R,s) =
      raw (P (tilt t ht)).shape (Q (tilt t ht)).shape s (bias q) r (bias p) t a
        (latitude R) (longitude R) := by
  have z : bias (1/2) = 0 := by norm_num [bias]
  simp only [mixedPrep,prepare hp h' ht hR,prior,den,z,raw]
  rw [show (tilt t ht).z = t from rfl]
  ring

include hR in
theorem price (P Q : Direction → Profile) (q r : ℝ) (s b : Bool) :
    let d := mixedPrep hp h' (preparation P) (preparation Q) (1/2) q r (tilt t ht)
    split (d true) ((R,s),b) + split (d false) ((R,s),b) =
      density (P (tilt t ht)).shape (Q (tilt t ht)).shape s b (bias q) r (bias p) t
        (latitude R) (longitude R) := by
  simp only [split,density,formula hp h' ht hR]

end Chart
end
end N18.Interpolation.LabelLaw.Ball

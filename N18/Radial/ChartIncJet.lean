import N18.Radial.ChartSigned

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


open Bank Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers


namespace Jet

def interpolate (F G H : Jet) := (((const 1).sub F).mul G).add (F.mul H)

theorem Smooth.interpolate {F G H : Jet} (hf : F.Smooth) (hg : G.Smooth) (hh : H.Smooth) :
    (F.interpolate G H).Smooth :=
  (((const_ok _).sub hf).mul hg).add (hf.mul hh)

theorem interpolate_val (F G H : Jet) (z : Point) :
    (F.interpolate G H).val z = blend (F.val z) (G.val z) (H.val z) := by
  simp only [interpolate,add,mul,sub_val,const,blend]

end Jet

namespace Zone
variable (D : Zone) (d : ℝ) (ps : List Patch) (s b : Bool) (i : Fin 13)

def atKnot (j : Fin 22) := (D.fraction d).interpolate
  (Jet.const (sumInc j lowPairs)) (Jet.const (sumInc j ps))

def latRatio :=
  (D.α.sin.sub (Jet.const (Lattice.low s b i))).scale
    (Lattice.high s b i - Lattice.low s b i)⁻¹

def incidence := (D.latRatio s b i).interpolate (D.atKnot d ps (startId s b i))
  (D.atKnot d ps (nextId s b i))

theorem atKnot_ok (j : Fin 22) : (D.atKnot d ps j).Smooth :=
  (D.c_ok.scale _).interpolate (Jet.const_ok _) (Jet.const_ok _)

theorem incidence_ok : (D.incidence d ps s b i).Smooth :=
  ((D.α_ok.sin.sub (Jet.const_ok _)).scale _).interpolate
    (D.atKnot_ok d ps _) (D.atKnot_ok d ps _)

theorem incidence_eq (hp : ps.all matchPair = true) {z : Point}
    (h : sin (D.α.val z) ∈ Icc (Lattice.z i.val:ℝ) (Lattice.z (i.val+1):ℝ)) :
    incidenceField (D.c.val z/d) ps s b (sin (D.α.val z)) = (D.incidence d ps s b i).val z := by
  have e : (D.fraction d).val z = D.c.val z/d := by
    change d⁻¹ * D.c.val z = _
    rw [div_eq_mul_inv,mul_comm]
  have f : (D.latRatio s b i).val z = frac s b i (sin (D.α.val z)) := by
    simp only [latRatio,Jet.scale,Jet.sub_val,frac,div_eq_mul_inv]
    rw [mul_comm]
    rfl
  simp only [field_eq_index hp,hat_sum s b i h,incidence,atKnot,Jet.interpolate_val,f,e,Jet.const]

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

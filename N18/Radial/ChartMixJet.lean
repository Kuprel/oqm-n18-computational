import N18.Radial.ChartThree

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


variable (d : ℝ)

theorem mix_eq (p q : Power.P) (z : Point) :
    (D.mix a d p q).val z =
      (1-D.c.val z/d)*Power.val ((D.X a).val z) p +
       (D.c.val z/d + sign a*D.c.val z*D.t.val z)*Power.val ((D.X a).val z) q := by
  have e : (D.fraction d).val z = D.c.val z/d := by
    change d⁻¹*D.c.val z = _
    rw [div_eq_mul_inv,mul_comm]
  unfold mix
  simp only [Jet.mul,Jet.add,Jet.sub_val,e,Jet.const]
  rfl

theorem as_three (p q : Three) (z : Point) :
    (D.combined a d p q).val z =
      (1-D.c.val z/d)*p.eval ((D.X a).val z) (D.α.sin.val z) ((D.U a).val z) +
        (D.c.val z/d+sign a*D.c.val z*D.t.val z)*
          q.eval ((D.X a).val z) (D.α.sin.val z) ((D.U a).val z) := by
  simp only [combined,Jet.mul,Jet.add,mix_eq,Three.eval]
  ring

theorem as_raw (hd : d ≠ 0) (p q : Ball.Data) (hp : p.Signs) (hq : q.Signs)
    (s : Bool) {z : Point} (hz : z ∈ cube Pair) :
    raw (p.model hp) (q.model hq) s d (D.c.val z/d) (D.c.val z) (D.t.val z) a
      (D.α.val z) (D.φ.val z) =
    (D.combined a d (Three.ofData p s) (Three.ofData q s)).val z := by
  rw [raw,Three.channel_eq,Three.channel_eq,D.as_three,D.X_eq a hz,D.U_eq]
  have e : D.c.val z/d * (1+sign a*d*D.t.val z) =
      D.c.val z/d+sign a*D.c.val z*D.t.val z := by field_simp
  rw [e]
  rfl

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

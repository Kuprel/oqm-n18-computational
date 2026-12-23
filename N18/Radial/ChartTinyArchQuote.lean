import N18.Radial.ChartTinyArchTicketed
import N18.Radial.ChartTinyDeltaRate
import N18.Radial.ChartTinyUpright

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Fixed Fixed.Interval

def Prepared (r : TinyNative.Delta.Rates) (Q : Scenario) :=
  r.p = Native.book (Source.first Q.T.t).data ∧
  r.q = Native.book Q.P.data ∧ r.d.interval.Holds Q.step⁻¹

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {R : Frame}

theorem flag_eq (B : Panel) : (directions B).flag = Wing.Cell.flag B.ring := by
  rcases B with ⟨⟨C,b,p⟩,n,j⟩
  cases C <;> rfl

theorem quote_ok (h : Setup g Q.T) (k : Prepared r Q) (hR : Interior R)
    (hv : (view g B l u).Holds Q.T R) {a e : Bool} (he : Q.T.eps R a = sign e) :
    (TinyNative.Delta.quoteAt r g (directions B) ((directions B).shift l u) (positionAt g B l u).z e a:ℝ)
      ≤ Q.T.rate B.ring.C R a Q.P Q.step := by
  have hz := (projected h B l u).z
  have ht := (projected h B l u).t
  have hc := (projected h B l u).c
  have he' : (one.flip e).Holds (Q.T.eps R a) := by
    rw [he,← mul_one (sign e)]
    exact one_ok.flip e
  have eq := shifted g B l u
  rw [TinyNative.Delta.quoteAt,rat_eq,Fast.Word.a_ok,k.1,k.2.1,
    show (directions B).k = Native.kind B.ring.C by rfl,
    Native.book_eq,Native.book_eq,store_eq,store_eq,Cap.FastCheck.mix_eq]
  simp only [Fast.Word.intersect_ok,Fast.Word.prod_ok,Fast.Word.add_ok,Fast.Word.sub_ok,
    Fast.Word.positive_ok,Fast.Word.one_ok,Fast.Word.sym_ok,Fast.Word.flip_ok,
    positionAt,hz,ht,hc,eq]
  have hh := ((hv.2.2.1.add ((he'.mul hv.1).mul hv.z)).mul (hv.invDen a))
  rw [← div_eq_mul_inv,← Tilt.star] at hh
  have hx := hh.inter (one_ok.sym (Q.T.star_range hR a))
  have hp := (Slopes.merged_ok Q.T B.ring.C hR a Q.P Q.step hx hv.z (hv.ax a) he'
    (hv.mix a k.2.2)).1
  unfold Window.ax Window.mix Window.invDen at hp
  exact hp

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

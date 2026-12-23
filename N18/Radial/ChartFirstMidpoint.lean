import N18.Radial.ChartFirstSpan
import N18.Radial.ChartFirstCut

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Real Mesh Fixed Pay Fast.Refine


variable {a b : ℝ}

theorem sin_mid (h : Latitude a b) :
    sin ((a+b)/2) - (sin a + sin b)/2 ∈ Icc 0 ((b-a)^2/8) := by
  have g := Mesh.sin_lower h (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  have k := Mesh.sin_upper h (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  rw [show blend (1/2) a b = (a+b)/2 by unfold blend; ring] at g k
  unfold blend at g k
  have d := mul_le_of_le_one_left (sq_nonneg (b-a)) (sin_le_one b)
  exact ⟨by linarith only [g],by linarith only [k,d]⟩

theorem cos_mid (h : Latitude a b) :
    cos ((a+b)/2) - (cos a + cos b)/2 ∈ Icc 0 ((b-a)^2/8) := by
  have k : Latitude (π/2-b) (π/2-a) :=
    ⟨sub_nonneg.mpr h.hi,sub_le_sub_left h.ord _,sub_le_self _ h.lo⟩
  have g := sin_mid k
  rw [show (π/2-b+(π/2-a))/2 = π/2-(a+b)/2 by ring, sin_pi_div_two_sub,
    sin_pi_div_two_sub,sin_pi_div_two_sub,add_comm (cos b),sub_sub_sub_cancel_left] at g
  exact g

def TrigAt (p : Ridge) (t : ℝ) :=
  p.z.interval.Holds (sin t) ∧ p.l.interval.Holds (cos t)

theorem widen_ok {D : Fast.Word} {r x : ℝ} (h : D.interval.Holds r)
    (hx : x ∈ Icc (0:ℝ) (r^2/8)) : (Spacing.widen D).interval.Holds x := by
  simp only [Spacing.widen,Fast.Word.pack_ok,Fast.Word.b_ok,Fast.Word.half_ok,
    Fast.Word.prod_ok]
  have e := (h.mul h).half.half.half.2
  rw [show r*r/2/2/2 = r^2/8 by ring] at e
  exact ⟨real_zero.le.trans hx.1,hx.2.trans e⟩

theorem midpoint_ok {D : Fast.Word} {p q : Ridge} (h : Latitude a b)
    (hd : D.interval.Holds (b-a)) (hp : TrigAt p a) (hq : TrigAt q b) :
    TrigAt (Spacing.middle D p q) ((a+b)/2) := by
  have z := (hp.1.add hq.1).half.add (widen_ok hd (sin_mid h))
  have l := (hp.2.add hq.2).half.add (widen_ok hd (cos_mid h))
  rw [add_sub_cancel] at z l
  simpa only [TrigAt,Spacing.middle,Fast.Word.add_ok,Fast.Word.half_ok] using And.intro z l

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

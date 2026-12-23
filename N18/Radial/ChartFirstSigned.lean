import N18.Radial.ChartFirstDeficit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Box Fixed Fixed.Series Mesh


/-- Signed lower bounds at the four chart corners may include separate
pointwise uncertainty terms. The curvature expense is computed before clipping. -/
def lowerWord (V : Interval) (E : Enclosure) (loss : ℤ) :=
  V.a - loss - (E.signed false).fine

variable {F : Jet} {B : Four → Interval} {A : Four → Enclosure}
    {loss m : Four → ℤ}

theorem signed_lower (hf : F.Smooth) (ha : ∀ k, (A k).Contains F)
    (hb : ∀ k, real ((B k).a - loss k) ≤ F.val (Box.vertex k))
    (hm : ∀ k, m k ≤ lowerWord (B k) (A k) (loss k)) :
    Box.Lower F.val (fun k => real (m k)) := by
  left
  let U := fun k => ((A k).signed false).room
  have br : Branch (-F.val) (Box.vertical U) := by
    have g : Branch (F.scale (sign false)).val (Box.vertical U) := by
      apply Branch.of_smooth (hf.scale _)
      intro k z hz i
      exact ((ha k z hz).signed false).diagonal i
    have e : (F.scale (sign false)).val = -F.val := by
      funext z
      simp [Jet.scale,sign]
    rwa [e] at g
  apply br.upper (fun _ => Enclosure.room_nn _)
  intro k
  have v := real_le (hm k)
  rw [lowerWord,real_sub] at v
  simp only [Pi.neg_apply]
  have p := Enclosure.fine_ok ((A k).signed false)
  unfold U
  linarith only [v,hb k,p]

theorem signed_minorant {a b : ℝ} (hf : F.Smooth) (ha : ∀ k, (A k).Contains F)
    (hb : ∀ k, real ((B k).a - loss k) ≤ F.val (Box.vertex k))
    (hm : ∀ k, m k ≤ lowerWord (B k) (A k) (loss k))
    (p : a ∈ Icc (0:ℝ) 1) (q : b ∈ Icc (0:ℝ) 1) :
    bilinear a b (real (m ((false,false),false,false))) (real (m ((false,false),false,true)))
      (real (m ((false,false),true,false))) (real (m ((false,false),true,true))) ≤
      F.val (make 0 0 a b) := by
  have h := signed_lower hf ha hb hm
  have u := h.bound (x:=0) (y:=0) (by norm_num) (by norm_num) p q
  simpa only [stencil,Mix.prod_value,Mix.pair_value,bilinear,blend,sub_zero,one_mul,zero_mul,
    add_zero] using u

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

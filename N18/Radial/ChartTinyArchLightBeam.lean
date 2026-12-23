import N18.Radial.ChartTinyArchLightLayer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Light
open Arch.Directed

variable {g : Base} {T : Tilt} {B : Panel} {l u : ℚ}

theorem panel_active (h : Setup g T) (hb : B.good)
    (hl : l < u) {a b : ℚ} (ha : 0 ≤ a) (h₁ : a ≤ b) {d : Table → ℝ}
    (hd : ∀ x ∈ (panel T B l u).cut 1, line a b ((panel T B l u).param x) ≤ d x) :
    (panel T B l u).Good d ⟨aligned g B l u,a,b,1⟩ := by
  refine ⟨ha,h₁,by simp,aligned_nn g B l u,hd,?_,?_⟩
  · intro p x hx
    have hz := (billed_ok h hb hx).1.upper hx.1.2 p
    have eq : (aligned g B l u).upper p = (meters g B l u).upper p := by
      simp only [aligned,Lumen.update,Envelope.upper]
    rw [← eq] at hz
    exact le_trans (le_of_eq (congrArg (bill mark (vector p)) (B.sector.tag_eq _ hx.1.1))) hz
  intro i f hf F P Q hQ hF
  exact refined h hb hl i hf hQ hF



variable {Q : Scenario} {p : Arch.Directed.Pair}

theorem beam_active (h : Setup g Q.T) (hb : B.good) (hl : l < u)
    {L : Beam} (hL : Ordered (L.block (meters g B l u) l u))
    (hd : ∀ x ∈ (panel Q.T B l u).cut 1, beam L (B.ring.y Q.T x.1.1) ≤ Arch.Directed.net Q p x) :
    (panel Q.T B l u).Good (Arch.Directed.net Q p) (L.block (aligned g B l u) l u) := by
  refine panel_active h hb hl hL.1 hL.2 ?_
  intro x hx
  exact (beam_line L hl (B.ring.y Q.T x.1.1)).trans_le (hd x hx)


end Light
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

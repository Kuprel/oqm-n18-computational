import N18.Radial.ChartTinyArchRiseSharp

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 350000
set_option maxRecDepth 5000

open Floe (Dilation larger beam_stretch)

variable {g : Base} {T : Tilt} {B : Panel} {l u q : ℚ}

theorem layer_active (h : Setup g T) (hb : B.good)
    (d : Dilation g T q) (h₀ : 0 ≤ l) (hl : l < u) {L : Beam}
    (hv : Ordered (L.block (aligned g B l u) l u)) {f : Table → ℝ}
    (hd : ∀ x ∈ (panel T B (q*l) (q*u)).cut 1, beam L (B.ring.y T x.1.1/q) ≤ f x) :
    (panel T B (q*l) (q*u)).Good f (raiseBy q (L.block (aligned g B l u) l u)) := by
  refine ⟨hv.1,hv.2,by simp [raiseBy,Beam.block],?_,?_,?_,?_⟩
  · intro i
    rw [raiseBy,Beam.block,factor_cap]
    exact mul_nonneg d.pos.le (aligned_nn ..)
  · intro x hx
    exact (beam_stretch L d.pos hl T B x).trans_le (hd x hx)
  · intro p x hx
    have hx' := larger d h₀ hl hx
    have he : Encloses (aligned g B l u) B.ring.C.straight B.ring.b x.1.1 := by
      simpa only [aligned,Encloses,positionAt,meters,exposure,Position.mask,make] using
        (billed_ok h hb hx').1
    rw [raiseBy,Beam.block,Rise.upper]
    exact (congrArg (bill mark (vector p)) (B.sector.tag_eq _ hx.1.1)).trans_le
      (he.upper hx.1.2 p)
  intro i t ht F P Q hQ hF
  rw [raiseBy,Beam.block]
  exact sharpened h hb d h₀ hl i ht hQ hF

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

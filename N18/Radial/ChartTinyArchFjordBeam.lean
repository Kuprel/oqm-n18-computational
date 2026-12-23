import N18.Radial.ChartTinyArchFjordSharp

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

variable {g : Base} {T : Tilt} {B : Panel} {l u q : ℚ}

theorem beam_stretch (L : Beam) (hq : 0 < q)
    (hl : l < u) (T : Tilt) (B : Panel) (x : Table) :
    line (L.atY l) (L.atY u) ((panel T B (q*l) (q*u)).param x) = beam L (B.ring.y T x.1.1/q) := by
  rw [← beam_line L hl]
  congr 1
  change (B.ring.y T x.1.1-↑(q*l)) / (↑(q*u)-↑(q*l)) = _
  rw [Rat.cast_mul,Rat.cast_mul,← mul_sub,div_mul_eq_div_div,sub_div,
      mul_div_cancel_left₀ _ (Rat.cast_pos.mpr hq).ne']

theorem layer_active (h : Setup g T) (hb : B.good)
    (d : Dilation g T q) (h₀ : 0 ≤ l) (hl : l < u) {L : Beam}
    (hv : Ordered (L.block (aligned g B l u) l u)) {f : Table → ℝ}
    (hd : ∀ x ∈ (panel T B (q*l) (q*u)).cut 1, beam L (B.ring.y T x.1.1/q) ≤ f x) :
    (panel T B (q*l) (q*u)).Good f (L.block (aligned g B l u) l u) := by
  refine ⟨hv.1,hv.2,by simp [Beam.block],aligned_nn g B l u,?_,?_,?_⟩
  · intro x hx
    exact (beam_stretch L d.pos hl T B x).trans_le (hd x hx)
  · intro p x hx
    have hx' := larger d h₀ hl hx
    have he : Encloses (aligned g B l u) B.ring.C.straight B.ring.b x.1.1 := by
      simpa only [aligned,Encloses,positionAt,meters,exposure,Position.mask,make] using
        (billed_ok h hb hx').1
    exact (congrArg (bill mark (vector p)) (B.sector.tag_eq _ hx.1.1)).trans_le
      (he.upper hx.1.2 p)
  intro i t ht F P Q hQ hF
  exact sharpened h hb d h₀ hl i ht hQ hF

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartMidCornerI

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real MidCalc

namespace Limit

structure Joint where
  ac : Words 8
  ad : Words 8
  bc : Words 8
  bd : Words 8

def joint (L : Strip) (E : Edges) : Joint :=
  ⟨L.cornerI E.a E.c,L.cornerI E.a E.d,L.cornerI E.b E.c,L.cornerI E.b E.d⟩

def Joint.limit (J : Joint) (A : Affine) (f : Bool) :=
  max (max (A.support J.ac f) (A.support J.ad f))
    (max (A.support J.bc f) (A.support J.bd f))

variable {P : Pane} {E : Edges} {k : ℕ}

theorem checked (p : P.Good) (h : E.Matches P 13)
    (L : Strip) (T : Block 8 (k+1)) (flip : Bool) :
    P.Checked L (shellReal T) (Envelope.dir flip) Strip.jitter
      (price ((joint L E).limit (Affine.ofRows T) flip)) := by
  obtain ⟨a,b,c,d⟩ := p.limits
  refine ⟨⟨_,L.cornerI_ok h.1 h.2.2.1 a c,cone T _ _ ?_⟩,
          ⟨_,L.cornerI_ok h.1 h.2.2.2 a d,cone T _ _ ?_⟩,
          ⟨_,L.cornerI_ok h.2.1 h.2.2.1 b c,cone T _ _ ?_⟩,
          ⟨_,L.cornerI_ok h.2.1 h.2.2.2 b d,cone T _ _ ?_⟩⟩
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

theorem nonnegative (A : Affine) : 0 ≤ price (trend A) := by
  have u : 0 ≤ weighted A 0 := by
    rw [weighted,sumI_eq]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg _ (sq_nonneg _)
    unfold Affine.reach mag rootUp
    rw [Int.ofNat_eq_natCast]
    split <;> omega
  have v : 0 ≤ trend A := u.trans (le_max_left _ _)
  exact div_nonneg (by exact_mod_cast v) price_pos.le

end Limit

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

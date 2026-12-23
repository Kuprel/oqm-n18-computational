import N18.Radial.ChartTinyDeltaBlocks
import N18.Radial.ChartTinyArchBalance

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Cap (mid)

def vector (p : Values) (i : Axis) := (TinyNative.Delta.entry (α := ℚ) p i:ℝ)

theorem symm (p : Values) (i : Axis) : vector p (Cap.swap i) = vector p i := rfl

theorem mass_eq (B : Block) (i : Axis) :
    (B.mass i:ℝ) = (B.e.cap i:ℝ) * (B.frac:ℝ) := by
  rw [Block.mass,Envelope.cap]
  split
  · next e => simp [e]
  simp

theorem line_pos {l u p t : ℝ} (hl : p ≤ l) (hu : p ≤ u) (ht : t ∈ Icc 0 1) :
    p ≤ line l u t :=
  le_trans (le_of_eq (show p = line p p t by unfold line; ring)) (line_le ht hl hu)

/-- A domain and the normalized radial parameter on it. -/
structure Region where
  points : Set Table
  param : Table → ℝ

namespace Region

def cut (S : Region) (f : ℝ) :=
  {x ∈ S.points | S.param x ∈ Ioc 0 f}

structure Good (S : Region) (d : Table → ℝ) (B : Block) : Prop where
  low : 0 ≤ B.low
  high : B.low ≤ B.high
  frac : B.frac ∈ Ioc (0:ℚ) 1
  cap : ∀ i, 0 ≤ B.e.cap i
  ask : ∀ x ∈ S.cut 1, line B.low B.high (S.param x) ≤ d x
  price : ∀ p : Values, ∀ x ∈ S.cut 1, bill mark (vector p) x ≤ (B.e.upper p:ℝ)
  lift : ∀ i (f : ℝ), f ∈ Ioc 0 1 →
    ∀ (F : Table → ℝ) (P Q : ℝ), 0 ≤ Q →
    (∀ x ∈ S.cut f, F x ≤ mid i x * max 0 (P-Q*S.param x)) →
    Major (S.cut f) F ((B.e.cap i:ℝ) * gain P Q f /2)

variable {S : Region} {d : Table → ℝ} {B : Block}

theorem Good.frac' (h : S.Good d B) : (B.frac:ℝ) ∈ Ioc 0 1 :=
  ⟨by exact_mod_cast h.frac.1,by exact_mod_cast h.frac.2⟩

theorem incl {f : ℝ} (h : f ≤ 1) : S.cut f ⊆ S.cut 1 :=
  fun _ g => ⟨g.1,g.2.1,g.2.2.trans h⟩

theorem Good.nonneg (h : S.Good d B) {x : Table} (hx : x ∈ S.cut B.frac) :
    0 ≤ d x := by
  have g := incl h.frac'.2 hx
  exact (line_pos (by exact_mod_cast h.low) (by exact_mod_cast h.low.trans h.high)
    ⟨g.2.1.le,g.2.2⟩).trans (h.ask _ g)

theorem Good.masses (h : S.Good d B) (i : Axis) :
    Major (S.cut B.frac) (mid i) (B.mass i) := by
  refine (h.lift i _ h.frac' (mid i) 1 0 le_rfl (by simp)).widen (le_of_eq ?_)
  rw [mass_eq]
  norm_num [gain]
  ring

end Region

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

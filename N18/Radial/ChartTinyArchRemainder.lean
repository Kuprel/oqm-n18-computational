import N18.Radial.ChartTinyArchRelief

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

variable {d : Table → ℝ} {D : Set Table} {bs : List Block}

theorem price (h : Cover d D bs) {w u : Values} (hw : ∀ i, 0 < vector w i)
    (hu : ∀ i, 0 ≤ vector u i) (i : Axis) {a : ℝ} (ha : 0 ≤ a)
    (hr : 0 < vector (Reserve.charges u bs w) i) :
    Major D (balance (vector w) d i a)
      (vector (Reserve.charges u bs w) i * a^2 / 2 + a*vector u i) := by
  let es := events (bids bs w) i
  have z : vector (Reserve.charges u bs w) i =
      (toQ (Reserve.score (TinyNative.Delta.entry u i) es):ℝ) := by
    rw [Reserve.charges,vector_create]
    rfl
  rw [z] at hr ⊢
  rw [toQ_real] at hr
  have hg : 0 < Reserve.score (TinyNative.Delta.entry u i) es := by
    have v := (lt_div_iff₀ scale_pos).mp hr
    rw [zero_mul] at v
    exact_mod_cast v
  have hx : 0 ≤ TinyNative.Delta.entry u i := Rat.cast_nonneg.mp (hu i)
  refine (h.gain hw i a).widen ?_
  unfold vector
  change fee a es / 2 ≤ _
  linarith only [relief_fee hx hg ha]

def remainder (v : Values) (d : Table → ℝ) (x : Table) :=
  d x - bill mark (vector v) x

theorem adjusted (h : Cover d D bs) {v : Values}
    (hv : checkBlocks (bs.map (Reserve.adjust v)) = true) :
    Cover (remainder v d) D (bs.map (Reserve.adjust v)) := by
  induction h with
  | nil q => exact .nil q
  | @cons D E S B bs g l f ih =>
    rw [List.map_cons] at hv ⊢
    rw [checkBlocks,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
    refine .cons (S := S) ⟨hv.1.1,hv.1.2,g.frac,g.cap,?_,g.price,g.lift⟩ (ih hv.2) f
    intro x hx
    simp only [Reserve.adjust,Rat.cast_sub,remainder,line]
    have z := g.ask x hx
    rw [line] at z
    linarith only [z,g.price v x hx]

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

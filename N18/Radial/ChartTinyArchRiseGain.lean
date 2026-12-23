import N18.Radial.ChartTinyArchRiseBase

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
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {q : ℚ} {d : Table → ℝ} {D A : Set Table} {bs : List Block}

theorem claim (hq : 0 < q) {S : Region} {B : Block}
    (h : S.Good d (raiseBy q B)) {w : Values} (hw : ∀ i, 0 < vector w i)
    (i : Axis) (a : ℝ) :
    Major (S.cut B.frac) (balance (vector w) d i a)
      (q * (fee a ((B.bid w).entries (B.mass i))/2)) := by
  let j := B.bid w
  have hj : j.a < j.b := (h.quote w).1
  refine (h.lift i _ h.frac' _ (a-toQ j.a) (rate j B.frac)
    (rate_pos hj h.frac'.1).le ?_).widen ?_
  · intro x hx
    rw [← sub_add_eq_sub_sub]
    exact balance_le hw le_rfl (h.rate_bound hw hx)
  rw [raiseBy,factor_cap,Rat.cast_mul,mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (paid hj h.frac'.1 (mass_eq B i).ge a) (by norm_num))
    (Rat.cast_nonneg.mpr hq.le)

theorem gain (hq : 0 < q) (h : Cover d D (lengthen q bs))
    {w : Values} (hw : ∀ i, 0 < vector w i) (i : Axis) (a : ℝ) :
    Major D (balance (vector w) d i a) (q * (fee a (events (bids bs w) i)/2)) := by
  induction bs generalizing D with
  | nil =>
    change Cover d D [] at h
    cases h with
    | nil z =>
      simp only [bids,List.map_nil,events,List.flatMap_nil,fee_nil,zero_div,mul_zero]
      exact Major.none (fun _ hx => (z hx).elim)
  | cons b bs ih =>
    change Cover d D (raiseBy q b :: lengthen q bs) at h
    cases h with
    | cons g r sub =>
      rw [bids,List.map_cons,events,List.flatMap_cons,fee_append,add_div,mul_add]
      exact (claim hq g hw i a).pair (ih r) (fun _ hx => sub hx)

def normalized (q : ℚ) (A : Set Table) (i : Axis) :=
  Cap.twin (masses A) i / q

def shareBy (q : ℚ) (d : Table → ℝ) (A : Set Table) (w : Values) (i : Axis) :=
  Column.assigned d A w i / q

theorem supported (hq : 0 < q) (g : Cover d D (lengthen q bs)) {w : Values} (hw : ∀ i, 0 < vector w i)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ D) (i : Axis) (a : ℝ) (_ : 0 ≤ a) :
    2*a*normalized q A i - shareBy q d A w i ≤ fee a (events (bids bs w) i) := by
  have h := (gain hq g hw i a).integral (((Cap.mid_int _).const_mul _).sub
    (portion_int hw hd hi _)).integrableOn sub
  simp only [balance] at h
  rw [integral_sub ((Cap.mid_int _).const_mul _).integrableOn
    (portion_int hw hd hi _).integrableOn,integral_const_mul,Cap.mid_total] at h
  rw [normalized,shareBy,Column.assigned,← mul_div_assoc,← sub_div,
    div_le_iff₀ (Rat.cast_pos.mpr hq)]
  linarith only [h]

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

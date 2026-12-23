import N18.Radial.ChartTinyArchRegion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Region
variable {S : Region} {d : Table → ℝ} {B : Block}

theorem cash_eq (B : Block) (x : ℚ) :
    (B.cash x:ℝ) = line B.low B.high x := by
  simp [line,Block.cash]

theorem Good.cash_pos (h : S.Good d B) : 0 ≤ B.cash B.frac := by
  have g : (0:ℝ) ≤ B.cash B.frac := by
    rw [cash_eq]
    exact line_pos (by exact_mod_cast h.low) (by exact_mod_cast h.low.trans h.high)
      ⟨h.frac'.1.le,h.frac'.2⟩
  exact_mod_cast g

theorem Good.quote (h : S.Good d B) (w : Values) :
    (B.bid w).a < (B.bid w).b ∧
      (toQ (B.bid w).a:ℝ) * (max (1/1000000000000:ℚ) (B.e.upper w) : ℚ) ≤ B.low ∧
      (toQ (B.bid w).b:ℝ) * (max (1/1000000000000:ℚ) (B.e.upper w) : ℚ) ≤ B.cash B.frac := by
  let v := max (1/1000000000000:ℚ) (B.e.upper w)
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  rw [Block.bid,max_eq_right h.low,max_eq_right h.cash_pos]
  obtain ⟨hj,h₁,h₂⟩ := tickets (B.low/v) (B.cash B.frac/v)
  exact ⟨hj,by exact_mod_cast ((le_div_iff₀ hv).mp h₁),by exact_mod_cast ((le_div_iff₀ hv).mp h₂)⟩

theorem Good.rate_bound (h : S.Good d B) {w : Values} (hw : ∀ i, 0 < vector w i)
    {x : Table} (hx : x ∈ S.cut B.frac) :
    ((toQ (B.bid w).a:ℝ) + rate (B.bid w) B.frac * S.param x) * bill mark (vector w) x ≤ d x := by
  let j := B.bid w
  let t := S.param x / (B.frac:ℝ)
  let v : ℚ := max (1/1000000000000) (B.e.upper w)
  have hf := h.frac'.1
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨(div_pos hx.2.1 hf).le, (div_le_one hf).mpr hx.2.2⟩
  have hz : S.param x = (B.frac:ℝ)*t := (mul_div_cancel₀ _ hf.ne').symm
  have hj : (toQ j.a:ℝ) + rate j B.frac * S.param x = line (toQ j.a) (toQ j.b) t := by
    rw [hz,← mul_assoc,rate,div_mul_cancel₀ _ hf.ne']
    unfold line
    ring
  rw [hj]
  rcases le_total (line (toQ j.a) (toQ j.b) t) 0 with he|he
  · have hv : 0 ≤ bill mark (vector w) x :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mark_nn _ _) (hw i).le
    exact (mul_nonpos_of_nonpos_of_nonneg he hv).trans (h.nonneg hx)
  obtain ⟨_,ha,hb⟩ := h.quote w
  have hm : bill mark (vector w) x ≤ (v:ℝ) :=
    (h.price w x (incl h.frac'.2 hx)).trans (Rat.cast_le.mpr (le_max_right ..))
  refine (mul_le_mul_of_nonneg_left hm he).trans (le_trans ?_ (h.ask x (incl h.frac'.2 hx)))
  rw [hz]
  convert line_le ht ha hb using 1
  · rfl
  · unfold line j v; ring
  rw [cash_eq]; unfold line; ring

end Region

namespace Region
variable {S : Region} {d : Table → ℝ} {B : Block}

theorem Good.claim (h : S.Good d B) {w : Values} (hw : ∀ i, 0 < vector w i)
    (i : Axis) (a : ℝ) :
    Major (S.cut B.frac) (balance (vector w) d i a)
      (fee a ((B.bid w).entries (B.mass i))/2) := by
  let j := B.bid w
  have hj := (h.quote w).1
  refine (h.lift i _ h.frac' _ (a-toQ j.a) (rate j B.frac)
    (rate_pos hj h.frac'.1).le ?_).widen ?_
  · intro x hx
    rw [← sub_add_eq_sub_sub]
    exact balance_le hw le_rfl (h.rate_bound hw hx)
  exact div_le_div_of_nonneg_right (paid hj h.frac'.1 (mass_eq B i).ge a) (by norm_num)

end Region

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

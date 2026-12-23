import N18.Radial.ChartTinyAllowance

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

def crest (s b : Bool) (l u : ℚ) : Vector := fun i =>
  let k := catalogue i
  if (s,b) = (k.straight,k.positive) then
    max 0 (Pole.rise k.l k.m u - Pole.rise k.m k.r l) else 0

theorem crest_nn (s b : Bool) (l u : ℚ) (i : KeyId) : 0 ≤ crest s b l u i := by
  unfold crest
  dsimp only
  split
  · exact le_max_left _ _
  exact le_rfl

theorem rise_mono {l u : ℝ} (h : l ≤ u) : Monotone (Hats.rise l u) := by
  rcases h.eq_or_lt with g|g
  · intro x y _
    simp [g,Hats.rise]
  intro x y h
  rw [Tiny.rise_eq g,Tiny.rise_eq g]
  exact min_le_min le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_sub_right h l) (inv_nonneg.mpr (sub_nonneg.mpr g.le))))

theorem crest_ok (s b : Bool) {l u : ℚ} {R : Frame} (hz : Hats.height R ∈ Icc (l:ℝ) u)
    (i : KeyId) : Bank.hat i s b (Hats.height R) ≤ crest s b l u i := by
  unfold crest Bank.hat
  dsimp only
  split
  · rw [Rat.cast_max, Rat.cast_sub,Pole.rise_eq,Pole.rise_eq]
    have a := Lattice.hats i
    exact le_max_of_le_right (sub_le_sub (rise_mono a.mid hz.2) (rise_mono a.mid' hz.1))
  simp

theorem crest_cost (s b : Bool) {l u : ℚ} {R : Frame} (hz : Hats.height R ∈ Icc (l:ℝ) u)
    {p : Vector} (hp : ∀ i, 0 ≤ Pole.flat p i) {α : ℚ} (ha : 0 < (α:ℝ)) :
    α * bill mark (Pole.flat p) (tag s b R) ≤ (Pole.dot (fun i => α * crest s b l u i) p:ℝ) := by
  have e (j : Axis) : mark j (tag s b R) =
      Bank.hat j.1 s b (Hats.height R)*slot R j.2 := by
    simp only [mark,feature,columnValue,tag,Bank.hat,Node.component,Node.weight,
      Key.node,Hats.height,ite_mul,zero_mul]
  rw [bill,Fintype.sum_prod_type,cast_dot]
  simp only [e,Pole.flat,← Finset.sum_mul,← Finset.mul_sum,slot_one,mul_one]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc,Rat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (crest_ok _ _ hz i) ha.le) (hp (i,true,0))

theorem crest_shade {T : Tilt} (h : Near T) (s b : Bool) {l u : ℚ} {R : Frame}
    (hR : Interior R) (hz : Hats.height R ∈ Icc (l:ℝ) u) (hf : (rect T.rot R).1 ≤ u)
    (i : Axis) :
    mid i (tag s b R) ≤ (crest s b l u i.1:ℝ)*(wave i (rect T.rot R).2 + allowance u) := by
  rw [mid_eq i s b hR]
  have hn : 0 ≤ shape i.2.2 (Phase.x R^2) := by
    rw [← longitude_eq,← mul_div_cancel₀ (longitude R) Real.pi_pos.ne',← wave_eq i]
    exact wave_nn _ _
  exact mul_le_mul (crest_ok _ _ hz _) (wave_bound h R i hz.2 hf) hn
    (by exact_mod_cast crest_nn ..)

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

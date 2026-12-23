import N18.Radial.ChartTinyArchGlowRatio

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Glow
open TinyNative.Delta.Glint Fixed Fixed.Interval

open Arch.Directed

def glazed (g : Base) (B : Panel) (l u : ℚ) :=
  Glint.sheet Native.table g (directions B) l u

theorem checks (g : Base) (B : Panel) (l u : ℚ) (j : Fin 3) :
    let Y := positionAt g B l u
    let r := Glint.ratios Y.f Y.z
    let q := Glint.tune Y.weights
    (glazed g B l u).e.mass.get j = Glint.weight r q j *
      (TinyNative.Delta.amounts (Glint.source r q j)
        (TinyNative.Delta.arc B.n B.j) g.ik (u-l)).get (Glint.index r j) := by
  simp only [glazed,Glint.sheet,Glint.amounts,TinyNative.Delta.amounts,Native.get_ofFn]
  rfl

theorem one_bound {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) {l u : ℚ} (hl : l < u) (i : Axis) (j : Fin 3) :
    Major ((panel T B l u).cut 1) (one K i j)
      (TinyNative.Delta.Directed.fee U i (glazed g B l u) j : ℝ) := by
  let Y := positionAt g B l u
  let r := Glint.ratios Y.f Y.z
  let q := Glint.tune Y.weights
  have hq : 0 < q := tune_pos _
  have hw : 0 ≤ (Glint.weight r q j : ℝ) := Rat.cast_nonneg.mpr (weight_pos _ _ hq _).le
  let S := glazed g B l u
  let H := max (0:ℝ) (Vane.level U i S j) * 2
  have hn : 0 ≤ H := mul_nonneg (le_max_left _ _) (by norm_num)
  rw [TinyNative.Delta.Directed.fee,Rat.cast_mul,Rat.cast_mul,
    Rat.cast_max,Rat.cast_zero,Rat.cast_ofNat,mul_comm (2:ℝ) (max _ _)]
  rw [checks,Rat.cast_mul,← mul_assoc]
  have ht := mul_nonneg hn hw
  by_cases hm : ((panel T B l u).cut 1).Nonempty
  · obtain ⟨y,hy⟩ := hm
    have he := projected h B l u
    refine panel_sum hl (periodic (Glint.source r q j) (Glint.index r j)) (periodic_cont ..)
      (nonnegative r q j) ht ?_ ?_
    · intro x hx
      have hz := sight h hb hx.1.1
      have hR := hx.1.2
      have z : Y.z.interval.Holds (Hats.height x.1.1) := he.z.symm ▸ hz.z
      have a : Y.f.interval.Holds (rect T.rot x.1.1).1 := he.f.symm ▸ hz.r
      have ey : S.y = Vane.longitude (sweepAt g (directions B) l u) := by simp only [S,glazed,Glint.sheet]
      have v := level_ok hR B.ring.C.straight B.ring.b (P := S)
        (by rw [ey]; exact he.longitude hz)
        (by simpa only [S,glazed,Glint.sheet,Encloses,meters,exposure] using (billed_ok h hb hx).1) hu i j
      have e := congrArg (one K i j) (B.sector.tag_eq _ hx.1.1)
      rw [mul_assoc]
      exact e.trans_le (v.trans (mul_le_mul_of_nonneg_left (Glow.angular hR a z hq j) hn))
    have hk : g.ik.interval.Holds T.k⁻¹ := he.ik.symm ▸ (sight h hb hy.1.1).ik
    have h₀ := (calibrated hb).amount hk (Glint.source r q j) (Glint.index r j) (u-l)
    rw [Rat.cast_sub] at h₀
    exact h₀
  exact Major.widen (Major.none (fun _ hx => (hm ⟨_,hx⟩).elim))
    (mul_nonneg ht (Rat.cast_nonneg.mpr (amount_nn ..)))


end Glow
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

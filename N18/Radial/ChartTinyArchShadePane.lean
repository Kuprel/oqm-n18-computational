import N18.Radial.ChartTinyArchLeeRows
import N18.Radial.ChartTinyDeltaShadeProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace ShadePay

open Arch.Directed Fixed Fixed.Interval

def glazed (g : Base) (B : Panel) (l u : ℚ) :=
  Shade.sheet Native.table g (directions B) l u

set_option maxHeartbeats 300000 in
theorem one_bound {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) {l u : ℚ} (hl : l < u) (i : Axis) (j : Fin 3) :
    Major ((panel T B l u).cut 1) (one K i j)
      (TinyNative.Delta.Directed.fee U i (glazed g B l u) j : ℝ) := by
  let M := (TinyNative.Delta.amounts Shade.flat (TinyNative.Delta.arc B.n B.j) g.ik (u-l)).get j
  let G := Glow.glazed g B l u
  let S := glazed g B l u
  have e : S.e.mass.get j = min (G.e.mass.get j) M := by
    simp only [S,glazed,Shade.sheet,Native.get_ofFn]
    rfl
  change Major _ _ (TinyNative.Delta.Directed.fee U i S j : ℝ)
  have lv : Vane.level U i S j = Vane.level U i G j := by
    simp only [Vane.level,S,glazed,Shade.sheet,G,Glow.glazed]
  rw [TinyNative.Delta.Directed.fee,e,lv]
  by_cases h₀ : G.e.mass.get j ≤ M
  · rw [min_eq_left h₀]
    have hg := Glow.one_bound h hu hb hl i j
    rw [TinyNative.Delta.Directed.fee] at hg
    exact hg
  rw [min_eq_right (le_of_not_ge h₀)]
  let H := max (0:ℝ) (Vane.level U i G j) * 2
  have hn : 0 ≤ H := mul_nonneg (le_max_left _ _) (by norm_num)
  rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_max,Rat.cast_zero,Rat.cast_ofNat,
    mul_comm (2:ℝ) (max _ _)]
  change Major _ _ (H * (M:ℝ))
  by_cases hm : ((panel T B l u).cut 1).Nonempty
  · obtain ⟨y,hy⟩ := hm
    have he := projected h B l u
    refine panel_sum hl (periodic Shade.flat j) (periodic_cont ..)
      (by intro y; simp [periodic,Shade.flat]) hn ?_ ?_
    · intro x hx
      have hz := sight h hb hx.1.1
      have hR := hx.1.2
      have ey : G.y = Vane.longitude (sweepAt g (directions B) l u) := by
        simp only [G,Glow.glazed,Glint.sheet]
      have v := level_ok hR B.ring.C.straight B.ring.b (P := G)
        (by rw [ey]; exact he.longitude hz)
        (by simpa only [G,Glow.glazed,Glint.sheet,Encloses,meters,exposure] using (billed_ok h hb hx).1) hu i j
      have ec := congrArg (one K i j) (B.sector.tag_eq _ hx.1.1)
      refine ec.trans_le (v.trans (mul_le_mul_of_nonneg_left ?_ hn))
      have hlx : Phase.x x.1.1^2 ∈ Icc (0:ℝ) 1 := by rw [← longitude_eq]; exact Cap.cos_bound _
      simpa [periodic,Shade.flat] using Cap.shape_le j hlx
    have hk : g.ik.interval.Holds T.k⁻¹ := he.ik.symm ▸ (sight h hb hy.1.1).ik
    have h₁ := (calibrated hb).amount hk Shade.flat j (u-l)
    rw [Rat.cast_sub] at h₁
    exact h₁
  exact Major.widen (Major.none (fun _ hx => (hm ⟨_,hx⟩).elim))
    (mul_nonneg hn (Rat.cast_nonneg.mpr (amount_nn ..)))

end ShadePay

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

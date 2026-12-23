import N18.Radial.ChartTinyArchVaneLayer
import N18.Radial.ChartTinyDeltaDirected

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Directed

def pane (g : Base) (B : Panel) (l u : ℚ) :=
  Vane.sheet Native.table g (directions B) l u

theorem checks (g : Base) (B : Panel) (l u : ℚ) (j : Fin 3) :
    (pane g B l u).e.mass.get j =
      (TinyNative.Delta.amounts (ratios (positionAt g B l u).f (positionAt g B l u).z)
        (TinyNative.Delta.arc B.n B.j) g.ik (u-l)).get j := rfl

theorem one_bound {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) {l u : ℚ} (hl : l < u) (i : Axis) (j : Fin 3) :
    Major ((panel T B l u).cut 1) (one K i j)
      (TinyNative.Delta.Directed.fee U i (pane g B l u) j : ℝ) := by
  let Y := positionAt g B l u
  let r := ratios Y.f Y.z
  let S := pane g B l u
  let H := max (0:ℝ) (Vane.level U i S j) * 2
  have hn : 0 ≤ H := mul_nonneg (le_max_left _ _) (by norm_num)
  rw [TinyNative.Delta.Directed.fee,Rat.cast_mul,Rat.cast_mul,
    Rat.cast_max,Rat.cast_zero,Rat.cast_ofNat,mul_comm (2:ℝ) (max _ _)]
  by_cases hm : ((panel T B l u).cut 1).Nonempty
  · obtain ⟨y,hy⟩ := hm
    have he := projected h B l u
    refine panel_sum hl (periodic r j) (periodic_cont ..)
      (periodic_nn (bounds_ok ..) _) hn ?_ ?_
    · intro x hx
      have hz := sight h hb hx.1.1
      have hR := hx.1.2
      have z : Y.z.interval.Holds (Hats.height x.1.1) := he.z.symm ▸ hz.z
      have a : Y.f.interval.Holds (rect T.rot x.1.1).1 := he.f.symm ▸ hz.r
      have ey : S.y = Vane.longitude (sweepAt g (directions B) l u) := by simp only [S,pane,Vane.sheet]
      have ee : S.e = meters g B l u := by simp only [S,pane,Vane.sheet,meters,exposure]
      have v := level_ok hR B.ring.C.straight B.ring.b (P := S)
        (by rw [ey]; exact he.longitude hz)
        (by rw [ee]; exact (billed_ok h hb hx).1) hu i j
      have e := congrArg (one K i j) (B.sector.tag_eq _ hx.1.1)
      exact e.trans_le (v.trans (mul_le_mul_of_nonneg_left (angular hR a z j) hn))
    have hk : g.ik.interval.Holds T.k⁻¹ := he.ik.symm ▸ (sight h hb hy.1.1).ik
    rw [checks]
    have h₀ := (calibrated hb).amount hk r j (u-l)
    rw [Rat.cast_sub] at h₀
    exact h₀
  exact Major.widen (Major.none (fun _ hx => (hm ⟨_,hx⟩).elim))
    (mul_nonneg hn (by rw [checks]; exact_mod_cast amount_nn ..))

end Directed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

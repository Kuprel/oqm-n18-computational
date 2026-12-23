import N18.Radial.ChartTinyArchFjordWindow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open TinyNative.Delta.Glint Fixed Fixed.Interval

open Arch.Directed

def plain (g : Base) (B : Panel) (l u : ℚ) :=
  let P := positionAt g B l (Fjord.stretch g*u)
  let e := meters g B l (Fjord.stretch g*u)
  let m := Glint.amounts (Glint.ratios P.f P.z) (Glint.tune P.weights) (directions B).a g.ik (u-l)
  Vane.Pane.mk { e with mass := m } (Vane.longitude P)

theorem checks (g : Base) (B : Panel) (l u : ℚ) (j : Fin 3) :
    let Y := positionAt g B l (Fjord.stretch g*u)
    let r := Glint.ratios Y.f Y.z
    let q := Glint.tune Y.weights
    (plain g B l u).e.mass.get j = Glint.weight r q j *
      (TinyNative.Delta.amounts (Glint.source r q j)
        (TinyNative.Delta.arc B.n B.j) g.ik (u-l)).get (Glint.index r j) := by
  simp only [plain,Glint.amounts,TinyNative.Delta.amounts,Native.get_ofFn]
  rfl

theorem one_plain {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) {l u : ℚ} {v : ℚ} (d : Dilation g T v) (h₀ : 0 ≤ l) (hl : l < u) (i : Axis) (j : Fin 3) :
    Major ((panel T B (v*l) (v*u)).cut 1) (one K i j)
      ((v:ℝ)*(TinyNative.Delta.Directed.fee U i (plain g B l u) j : ℝ)) := by
  let Y := positionAt g B l (Fjord.stretch g*u)
  let r := Glint.ratios Y.f Y.z
  let q := Glint.tune Y.weights
  have hq : 0 < q := Glow.tune_pos _
  have hw : 0 ≤ (Glint.weight r q j : ℝ) := Rat.cast_nonneg.mpr (Glow.weight_pos _ _ hq _).le
  let S := plain g B l u
  let H := max (0:ℝ) (Vane.level U i S j) * 2
  have hn : 0 ≤ H := mul_nonneg (le_max_left _ _) (by norm_num)
  rw [TinyNative.Delta.Directed.fee,Rat.cast_mul,Rat.cast_mul,
    Rat.cast_max,Rat.cast_zero,Rat.cast_ofNat,mul_comm (2:ℝ) (max _ _)]
  rw [checks,Rat.cast_mul,← mul_assoc (max _ _ * _),mul_left_comm (v:ℝ)]
  have ht := mul_nonneg hn hw
  by_cases hm : ((panel T B (v*l) (v*u)).cut 1).Nonempty
  · obtain ⟨y,hy⟩ := hm
    have he := projected h B l (Fjord.stretch g*u)
    refine panel_sum (mul_lt_mul_of_pos_left hl d.pos) (periodic (Glint.source r q j) (Glint.index r j)) (periodic_cont ..)
      (Glow.nonnegative r q j) ht ?_ ?_
    · intro x hx
      have hx' := larger d h₀ hl hx
      have hz := sight h hb hx'.1.1
      have hR := hx.1.2
      have z : Y.z.interval.Holds (Hats.height x.1.1) := he.z.symm ▸ hz.z
      have a : Y.f.interval.Holds (rect T.rot x.1.1).1 := he.f.symm ▸ hz.r
      have ey : S.y = Vane.longitude (sweepAt g (directions B) l (Fjord.stretch g*u)) := by simp only [S,plain,positionAt]
      have v := level_ok hR B.ring.C.straight B.ring.b (P := S)
        (by rw [ey]; exact he.longitude hz)
        (by simpa only [S,plain,Encloses] using (billed_ok h hb hx').1) hu i j
      have e := congrArg (one K i j) (B.sector.tag_eq _ hx.1.1)
      rw [mul_assoc]
      exact e.trans_le (v.trans (mul_le_mul_of_nonneg_left (Glow.angular hR a z hq j) hn))
    have hk : g.ik.interval.Holds T.k⁻¹ := he.ik.symm ▸ (sight h hb (larger d h₀ hl hy).1.1).ik
    have bound := (calibrated hb).amount hk (Glint.source r q j) (Glint.index r j) (u-l)
    rw [Rat.cast_sub] at bound
    exact fee_scaled d bound
  exact Major.widen (Major.none (fun _ hx => (hm ⟨_,hx⟩).elim))
    (mul_nonneg ht (mul_nonneg (Rat.cast_nonneg.mpr d.pos.le) (Rat.cast_nonneg.mpr (amount_nn ..))))

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

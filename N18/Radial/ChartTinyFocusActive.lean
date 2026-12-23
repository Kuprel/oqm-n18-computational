import N18.Radial.ChartTinyFocusDemand

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta
theorem Slab.bound (S : Slab) {D : Set Table} {T : Tilt} {a b : ℝ} {F : Table → ℝ} {H : ℝ}
    (sub : D ⊆ S.points T) (low : ∀ x ∈ D, a ≤ S.L.y T x.1.1)
    (cap : ∀ x ∈ D, S.L.y T x.1.1 ≤ b)
    (nn : 0 ≤ H) (ub : ∀ x ∈ D, F x ≤ H) :
    Major D F (H*((S.β-S.α)*max 0 (b-a))) := by
  let c := max 0 (b-a)
  have hw : 0 ≤ c := le_max_left _ _
  have h : Major D F (H*((S.L.strip T S.α S.β S.ord).weight*((a+c)-a))) := by
    refine Major.strip S.L.ring.C.straight S.L.ring.b _ (le_add_of_nonneg_right hw) nn ?_
    intro x hx
    have hs := sub hx
    refine ⟨x.1.1,?_,hs.1.1,ub x hx⟩
    rw [Strip.band,S.L.strip_y]
    refine ⟨⟨low x hx,(cap x hx).trans ?_⟩,hs.2.2.2⟩
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  simpa only [Strip.weight,Leg.strip,div_one,add_sub_cancel_left] using h


open Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 550000

namespace Patch

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

variable {Q : Scenario} {r : TinyNative.Delta.Rates} {v : Axis → ℝ}

theorem cost_upper (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hg : B.Good)
    (hv : ∀ i, Tiny.partner i → v i = 0) (hx : x ∈ B.slab.points Q.T)
    {p : ℚ} (hp : Q.residual v x ≤ (p:ℝ)) :
    B.L.y Q.T x.1.1 ≤ ((B.cost g r).upper B.F.u p:ℝ) := by
  have hd := Rat.cast_le.mp ((cost_floor h k hg hv hx).trans hp)
  rw [Shifted.Charge.upper,if_neg (not_lt_of_ge hd)]
  split
  · next ha =>
    rw [Rat.cast_min,Rat.cast_div]
    refine le_min hx.2.2.1.2 ((le_div_iff₀ (by exact_mod_cast ha)).mpr ?_)
    rw [mul_comm]
    exact (cost_slope h k hg hv hx).trans hp
  exact hx.2.2.1.2

theorem mass_bound (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hg : B.Good)
    (hv : ∀ i, Tiny.partner i → v i = 0) {D : Set Table} (sub : D ⊆ B.slab.points Q.T)
    {p : ℚ} (hp : ∀ x ∈ D, Q.residual v x ≤ (p:ℝ))
    {F : Table → ℝ} {H : ℝ} (hn : 0 ≤ H) (hm : ∀ x ∈ D, F x ≤ H) :
    Major D F (H*((B.slab.β-B.slab.α)*((B.cost g r).mass B.F.u p:ℝ))) := by
  rw [Shifted.Charge.mass,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
  exact B.slab.bound sub (fun _ hx => cost_start h hg (sub hx) r)
    (fun x hx => cost_upper h k hg hv (sub hx) (hp x hx)) hn hm

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

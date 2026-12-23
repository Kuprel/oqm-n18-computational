import N18.Radial.ChartTinyLane

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur Finset Bank N18.Interpolation.LabelLaw.Ball.Offers


namespace Lane
variable (B : Lane) {D : Set Table} {f : Table → ℝ} {v : Axis → ℝ} {c t W : ℝ}

theorem vector_scale (s z : ℝ) :
    B.vector (s*z) = fun i => s * B.vector z i := by
  funext i
  unfold vector
  ring

theorem price_le {x : Table} (h : ∀ i, mark i x ≤ B.h i) (hv : ∀ i, 0 ≤ v i) :
    bill mark v x ≤ B.price v :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hv i)

theorem cap_force (sub : D ⊆ B.sites f c) (hc : 0 ≤ c) (ht : c ≤ t)
    (hv : ∀ i, 0 ≤ v i) (active : ∀ x ∈ D, f x ≤ t*bill mark v x) :
    B.capped D c (t*B.force v) := by
  intro x hx
  obtain ⟨Y,e,_,_,h,z,hz,g⟩ := sub hx
  rw [e]
  exact B.force_le hc ht hz (g.trans ((active x hx).trans
    (mul_le_mul_of_nonneg_left (B.price_le h hv) (hc.trans ht))))

theorem cap_width (sub : D ⊆ B.sites f c) (hc : 0 < c) (hv : ∀ i, 0 ≤ v i)
    (active : ∀ x ∈ D, f x ≤ c*bill mark v x) :
    B.capped D c (c*B.width v) := by
  intro x hx
  obtain ⟨Y,e,_,_,h,z,hz,g⟩ := sub hx
  rw [e]
  exact B.width_le hc hz (g.trans ((active x hx).trans
    (mul_le_mul_of_nonneg_left (B.price_le h hv) hc.le)))

theorem to_band {x : Table} {Y : Frame} (e : x = tag B.s B.b Y)
    (hθ : B.S.angle Y ∈ Icc B.S.α B.S.β) (hy : c*B.l ≤ B.S.y Y)
    (cap : B.capped D c W) (hx : x ∈ D) :
    Y ∈ B.S.band (c*B.l) (c*B.l + W) := by
  have a := cap x hx
  rw [e] at a
  exact ⟨⟨hy,sub_le_iff_le_add'.mp a⟩,hθ⟩

theorem charges (sub : D ⊆ B.sites f c) (cap : B.capped D c W) (hw : 0 ≤ W) :
    Charges D (B.vector W) := by
  have h : Charges D (fun i => B.h i * (B.S.weight*((c*B.l+W)-c*B.l))) := by
    refine Charges.strip B.s B.b B.S (le_add_of_nonneg_right hw) B.hh ?_
    intro x hx
    obtain ⟨Y,e,hθ,hy,b,_⟩ := sub hx
    exact ⟨Y,B.to_band e hθ hy cap hx,e,b⟩
  rw [add_sub_cancel_left] at h
  exact h

theorem charges_force (sub : D ⊆ B.sites f c) (hc : 0 ≤ c) (ht : c ≤ t)
    (hv : ∀ i, 0 ≤ v i) (active : ∀ x ∈ D, f x ≤ t*bill mark v x) :
    Charges D (fun i => t * B.vector (B.force v) i) := by
  rw [← B.vector_scale]
  exact B.charges sub (B.cap_force sub hc ht hv active)
    (mul_nonneg (hc.trans ht) (B.force_nn hv))

theorem charges_width (sub : D ⊆ B.sites f c) (hc : 0 < c)
    (hv : ∀ i, 0 ≤ v i) (active : ∀ x ∈ D, f x ≤ c*bill mark v x) :
    Charges D (fun i => c * B.vector (B.width v) i) := by
  rw [← B.vector_scale]
  exact B.charges sub (B.cap_width sub hc hv active) (mul_nonneg hc.le (B.width_nn v))

end Lane

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

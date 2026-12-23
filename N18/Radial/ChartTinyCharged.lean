import N18.Radial.ChartTinyMajor
import N18.Radial.ChartTinyShares
import N18.Radial.ChartTinyTilt

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


namespace Major
variable {A B : Set Table} {F : Table → ℝ} {u : ℝ}

theorem on_set (h : Major A F u) (hi : Integrable F tableLaw) (hm : MeasurableSet B)
    (sub : B ⊆ A) : (∫ x in B, F x ∂tableLaw) ≤ u :=
  h.integral hi.integrableOn (by
    filter_upwards [ae_restrict_mem hm] with x hx
    exact sub hx)

theorem on_interior (h : Major A F u) (hi : Integrable F tableLaw) (hm : MeasurableSet B)
    (sub : ∀ x ∈ B, Mesh.Interior x.1.1 → x ∈ A) :
    (∫ x in B, F x ∂tableLaw) ≤ u :=
  h.integral hi.integrableOn (by
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae Mesh.almost] with x hx hR
    exact sub x hx hR)

theorem masses {i : Axis} (h : Major A (mark i) u) (hm : MeasurableSet B)
    (sub : ∀ x ∈ B, Mesh.Interior x.1.1 → x ∈ A) : Tiny.masses B i ≤ u :=
  h.on_interior (mark_int i) hm sub

end Major

variable {A B : Set Table} {d : Table → ℝ} {p r c : Axis → ℝ} {K : Rates}

def reward (p : Axis → ℝ) (d : Table → ℝ) (i : Axis) (a : ℝ) (x : Table) :=
  a*mark i x - share p d i x

theorem reward_le {x : Table} {i : Axis} {a H w : ℝ}
    (hp : ∀ i, 0 < p i) (hm : mark i x ≤ H)
    (hd : w * bill mark p x ≤ d x) : reward p d i a x ≤ H * max 0 (a-w) := by
  have v := mul_le_mul (le_max_right 0 (a-w)) hm (mark_nn i x) (le_max_left _ _)
  unfold reward
  linarith only [v,share_floor (i := i) hp hd]

/-- A cover by strips with affine lower costs leads to a scalar
support test for each feature. -/
theorem Major.reward (s b : Bool) (S : Strip) {l t H P Q : ℝ} {i : Axis} (a : ℝ)
    (hp : ∀ i, 0 < p i) (hl : l ≤ t) (hn : 0 ≤ H) (hq : 0 ≤ Q)
    (h : ∀ x ∈ A, ∃ R ∈ S.band l t, x = tag s b R ∧
      mark i x ≤ H ∧ (P+Q*(S.y R-l)) * bill mark p x ≤ d x) :
    Major A (Tiny.reward p d i a) (H * (S.weight * gain (a-P) Q (t-l))/2) := by
  apply Major.affine s b S hl hn hq
  intro x hx
  obtain ⟨R,hr,e,m,f⟩ := h x hx
  exact ⟨R,hr,e,by rw [← sub_add_eq_sub_sub]; exact reward_le hp m f⟩

/-- It suffices to dominate the positive surplus on the interior of
any cover of the retained set. -/
theorem Obstruction.charged (ha : Obstruction K d A)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (row : ∀ i, quote K r i ≤ p i) (hc : ∀ i, masses A i ≤ c i)
    (hm : Measurable d) (hi : Integrable d tableLaw)
    (nn : ∀ x ∈ A, Mesh.Interior x.1.1 → 0 ≤ d x)
    (sub : ∀ x ∈ A, Mesh.Interior x.1.1 → x ∈ B)
    (test : ∀ i (a : ℝ), 0 ≤ a → a*r i ≤ c i →
      Major B (reward p d i a) (r i*a^2/2)) : False := by
  refine ha.paid hk hs hp hr row hc (share_int hp hm hi) hi ?_ ?_
  · filter_upwards [ae_restrict_mem ha.meas,ae_restrict_of_ae Mesh.almost] with x hx hR
    exact share_sum x (nn x hx hR)
  intro i a na ca
  have fi := (mark_int i).const_mul a
  have gi := share_int hp hm hi i
  have g := (test i a na ca).on_interior (fi.sub gi) ha.meas sub
  unfold reward at g
  rw [integral_sub fi.integrableOn gi.integrableOn,integral_const_mul] at g
  unfold masses totals
  linarith only [g]

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

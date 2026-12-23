import N18.Radial.ChartPeelDirect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


def Upper (J : Rates) (m u : Axis → ℝ) : Prop :=
  ∀ i, ∃ b p, 0 ≤ p ∧
    p * sizeLimit b + ∑ j : Axis, max 0 (J i j - p*sizeFee b j.1) * m j ≤ u i

variable {K J : Rates} {d : Table → ℝ} {A : Set Table}
    {m u : Axis → ℝ}

theorem Upper.bound (p : Upper J m u) (h : Obstruction K d A)
    (hm : ∀ i, masses A i ≤ m i) (i : Axis) :
    quote J (masses A) i ≤ u i := by
  obtain ⟨b,k,hk,t⟩ := p i
  exact (h.cap hm (J i) b hk).trans t

theorem Upper.simple (hj : ∀ i j, 0 ≤ J i j) (hu : ∀ i, quote J m i ≤ u i) :
    Upper J m u := by
  intro i
  refine ⟨false,0,le_rfl,?_⟩
  simp only [zero_mul,sub_zero,max_eq_right (hj i _),zero_add]
  exact hu i

inductive Reduction (K : Rates) (d : Table → ℝ) : (Axis → ℝ) → Prop where
  | finish {m v u : Axis → ℝ} (price : Upper K m v) (pay : Upper (direct K) m u)
      (cut : ∀ x, Interior x.1.1 → d x ≤ bill mark v x → bill mark u x ≤ d x) :
      Reduction K d m
  | step {m v z : Axis → ℝ} (price : Upper K m v)
      (bound : Charges (sublevel Set.univ d v) z)
      (next : Reduction K d (fun i => min (m i) (z i))) : Reduction K d m

theorem Reduction.reject (r : Reduction K d m) (h : Obstruction K d A)
    (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, live i = false → live j = false → K i j = 0)
    (hi : Integrable d tableLaw) (hm : ∀ i, masses A i ≤ m i) : False := by
  induction r with
  | finish p g cut =>
    exact Peel.reject h hs hz hi _ (g.bound h hm) fun x hx hr =>
      cut x hr (h.restrictTo (p.bound h hm) hx)
  | step p b _ ih =>
    apply ih
    intro i
    exact le_min (hm i) ((b i).masses h.meas fun _ hx _ =>
      ⟨Set.mem_univ _,h.restrictTo (p.bound h hm) hx⟩)

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartLatitudeMeridianCorridor
import N18.Radial.ChartAdaptiveAllPrices

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn
open Mesh First.Inland Threshold N18.Interpolation.LabelLaw.Ball.Offers

theorem narrow {a b i j : ℕ} (x y l r : ℕ) (h : Done a b i j)
    (u : a ≤ x ∧ y ≤ b ∧ i ≤ l ∧ r ≤ j ∧ b ≤ 1000000) : Done x y l r := by
  intro p t E hp hq ht hr hu he
  obtain ⟨ha,hb,hi,hj,hy⟩ := u
  refine h hp hq ht ⟨⟨(Corridor.rad_mono ha).trans hr.1.1,
    hr.1.2.trans (Corridor.rad_mono hb)⟩,?_⟩
    ⟨(Corridor.rad_mono hi).trans hu.1,hu.2.trans (Corridor.rad_mono hj)⟩ he
  rcases hr.2 with lt|eq
  · exact Or.inl (lt_of_lt_of_le lt (Corridor.rad_mono hb))
  · exact Or.inr (by omega)

theorem within {a b i j : ℕ} (h : First.Inland.Area.Done a b i j) (hi : 5000 ≤ i) :
    Done a b i j := by
  intro p t E hp hq ht hr hu he
  have e := (Corridor.rad_mono hi).trans hu.1
  unfold rad bias at e
  exact h hp ⟨by norm_num at e; linarith,hq⟩ ht hr hu he

theorem whole {i j : ℕ} (h : Done 0 1000000 i j)
    {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (hij : bias p ∈ Icc (rad i) (rad j)) : Quantum.ProjectiveOneBit p := by
  apply Offers.projective_of_tested hp hq
  intro t ht w
  have cover : First.Inland.Area.Span 0 1000000 t := by
    refine ⟨?_,Or.inr rfl⟩
    simpa [rad] using ht
  exact by_size (fun E he => h hp hq ht cover hij he) (Adaptive.innerLarge.valid hp hq ht) _
    (region_regular (demand_covariant hp hq) t ht w)

theorem through535 {i : ℕ} (h : Done 0 1000000 i 60000)
    {p : ℝ} (hp : (1 + rad i)/2 ≤ p) (hq : p ≤ 107/200) :
    Quantum.ProjectiveOneBit p := by
  rcases le_total p (53/100) with hq'|h53
  · have hi : 0 ≤ rad i := by unfold rad; positivity
    apply whole h (by linarith) hq'
    constructor
    · unfold bias; linarith
    · unfold bias rad; norm_num; linarith
  exact Curvature.projective_outer h53 hq

theorem focus (lower : Done 0 1000000 1000 5000) (upper : First.Inland.Area.Done 0 1000000 5000 60000)
    {p : ℝ} (hp : 1001/2000 ≤ p) (hq : p ≤ 107/200) :
    Quantum.ProjectiveOneBit p := by
  apply through535 (across lower (within upper le_rfl)) _ hq
  norm_num [rad]
  linarith

theorem lower_half (lower : Done 0 1000000 0 1000)
    (middle : Done 0 1000000 1000 5000) (upper : First.Inland.Area.Done 0 1000000 5000 60000)
    {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) :
    Quantum.ProjectiveOneBit p := by
  apply through535 (across (across lower middle) (within upper le_rfl)) _ hq
  simpa [rad] using hp

end Chart.Latitude.Dawn
end
end N18.Interpolation.LabelLaw.Ball

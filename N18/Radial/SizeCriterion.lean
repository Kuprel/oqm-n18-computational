import N18.Radial.WindowCoverage
import N18.Radial.NorthSize

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Threshold NorthSize

/-- Conditions on an actual northern set, as opposed to its numerical representation. -/
def Regular (E : Set Frame) : Prop :=
  MeasurableSet E ∧ flip ⁻¹' E = E

def Shape (E : Set Frame) : Prop :=
  Regular E ∧ q E ≤ 27/2000 ∧ uniform.real E ≤ 99/2000

theorem region_regular {D : Direction → Table → ℝ} (hd : Covariant D)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (w : Threshold.Even) :
    Regular (region (D (tilt s hs)) w) :=
  ⟨region_meas (hd.meas _) w,region_flip hd s hs w⟩

def BySize (P : Set Frame → Prop) (a b : ℝ) : Prop :=
  ∀ E, Regular E → q E ∈ Icc a b → P E

structure Larger (P : Set Frame → Prop) : Prop where
  first : BySize P (27/2000) (9/200)
  second : BySize P (9/200) (3/20)
  third : BySize P (3/20) (9/10)
  last : BySize P (9/10) 1

theorem by_size {P : Set Frame → Prop}
    (n : ∀ E, Shape E → P E) (h : Larger P) (E : Set Frame) (hr : Regular E) : P E := by
  rcases le_total (q E) (27/2000) with e|e
  · exact n E ⟨hr,e,small e⟩
  rcases le_total (q E) (9/200) with f|f
  · exact h.first E hr ⟨e,f⟩
  rcases le_total (q E) (3/20) with g|g
  · exact h.second E hr ⟨f,g⟩
  rcases le_total (q E) (9/10) with k|k
  · exact h.third E hr ⟨g,k⟩
  exact h.last E hr ⟨k,(NorthSize.range E).2⟩

namespace Offers

def paid {p s : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100) (hs : s ∈ Icc (0:ℝ) 1)
    (E : Set Frame) : Prop :=
  let d := required h hq (tilt s hs)
  cost (interpolation p) highPairs (coordinates E) d ≤ ∫ R in E, d (northTag R) ∂uniform

def smallChecks : Prop :=
  ∀ {p s : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100) (hs : s ∈ Icc (0:ℝ) 1),
    ∀ E, Shape E → paid h hq hs E

def largerChecks : Prop :=
  ∀ {p s : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100) (hs : s ∈ Icc (0:ℝ) 1),
    Larger (paid h hq hs)

theorem projective_of_sizes (n : smallChecks) (hL : largerChecks)
    {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100) : Quantum.ProjectiveOneBit p := by
  apply projective_of_tested h hq
  intro s hs w
  exact by_size (n h hq hs) (hL h hq hs) _ (region_regular (demand_covariant h hq) s hs w)

end Offers

namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers

def paid {p s : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200) (hs : s ∈ Icc (0:ℝ) 1)
    (E : Set Frame) : Prop :=
  let d := needed h hq (tilt s hs)
  cost (t p) outerPairs (coordinates E) d ≤ ∫ R in E, d (northTag R) ∂uniform

def smallChecks : Prop :=
  Mesh.ForCells fun p s =>
    ∀ (h : 1/2 ≤ p) (hq : p ≤ 107/200) (hs : s ∈ Icc (0:ℝ) 1),
      ∀ E, Shape E → paid h hq hs E

def largerChecks : Prop :=
  ∀ {p s : ℝ} (_ : 53/100 ≤ p) (h : 1/2 ≤ p) (hq : p ≤ 107/200) (hs : s ∈ Icc (0:ℝ) 1),
    Larger (paid h hq hs)

theorem projective_of_sizes (n : smallChecks) (hL : largerChecks)
    {p : ℝ} (h₀ : 53/100 ≤ p) (hq : p ≤ 107/200) : Quantum.ProjectiveOneBit p := by
  have h : 1/2 ≤ p := by linarith
  apply projective_of_tested h hq
  intro s hs w
  have hn := Mesh.from_cells n (show p ∈ Icc (53/100:ℝ) (107/200) from ⟨h₀,hq⟩) hs
  exact by_size (hn h hq hs) (hL h₀ h hq hs) _ (region_regular (needed_covariant h hq) s hs w)

end Bridge

theorem below535 (hn : Offers.smallChecks) (hL : Offers.largerChecks)
    (bn : Bridge.smallChecks) (bL : Bridge.largerChecks)
    {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200) : Quantum.ProjectiveOneBit p := by
  rcases le_total p (53/100) with e|e
  · exact Offers.projective_of_sizes hn hL h e
  · exact Bridge.projective_of_sizes bn bL e hq
end
end N18.Interpolation.LabelLaw.Ball

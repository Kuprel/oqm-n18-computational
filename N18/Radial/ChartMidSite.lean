import N18.Radial.ChartMidBand

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


structure Site where
  outer : Bool
  pole : Bool
  bias : ℕ
  tilt : ℕ
  deriving DecidableEq

namespace Site

def initial (p : Bool) := if p then Middle.polar else Middle.regular
def final (w : Bool) := if w then wide else high
def patches (w : Bool) := if w then outerPairs else highPairs
def endpoint (w : Bool) : ℝ := if w then 7/100 else 3/50

variable (s : Site)

def Valid := s.bias ≤ (if s.outer then 70000 else 60000) ∧ s.tilt ≤ 1000000

theorem interval (h : s.Valid) :
    Mesh.rad s.bias ∈ Icc 0 (endpoint s.outer) := by
  have hh : (s.bias:ℝ) ≤ (if s.outer then 70000 else 60000) := by
    exact_mod_cast h.1
  refine ⟨by unfold Mesh.rad; positivity,?_⟩
  unfold Mesh.rad endpoint
  split_ifs at hh ⊢ <;> linarith

theorem total (h : s.Valid) :
    coupled (Mesh.rad s.bias / endpoint s.outer) (patches s.outer) (slices Set.univ) = 1 := by
  have bot := (s.interval h).1
  have top := (s.interval h).2
  let p := (1+Mesh.rad s.bias)/2
  have hp : 1/2 ≤ p := by dsimp [p]; linarith only [bot]
  have hc : 2*p-1 = Mesh.rad s.bias := by dsimp [p]; ring
  cases w : s.outer
  · rw [w] at top
    have t := covered_mass hp (by norm_num [endpoint] at top; dsimp [p]; linarith)
    rw [interpolation,hc] at t
    exact t
  · rw [w] at top
    have t := Bridge.covered_mass hp (by norm_num [endpoint] at top; dsimp [p]; linarith)
    rw [Bridge.t,hc] at t
    exact t

def surface (h : s.Valid) : Surface :=
  let ht : Mesh.rad s.tilt ∈ Icc (0:ℝ) 1 := by
    have u : (s.tilt:ℝ) ≤ 1000000 := by exact_mod_cast h.2
    unfold Mesh.rad
    exact ⟨by positivity,by linarith⟩
  let e := Middle.normalization (initial s.pole) (final s.outer)
    (by unfold endpoint; split <;> norm_num) (by unfold endpoint; split <;> norm_num)
    (s.interval h) ht
  { ps := patches s.outer
    r := Mesh.rad s.bias / endpoint s.outer
    D := Middle.atTilt (initial s.pole) (final s.outer) (endpoint s.outer)
      (Mesh.rad s.bias) (Mesh.rad s.tilt)
    pairs := by unfold patches; split; exact known_wide; exact known_high
    checked := by
      unfold patches
      split
      · exact ((Bool.and_eq_true _ _).mp outer_check).1
      · exact ((Bool.and_eq_true _ _).mp high_check).1
    total := s.total h
    integrable := e.1
    unit := e.2 }

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

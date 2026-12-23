import N18.Radial.ChartPanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh Real N18.Interpolation.LabelLaw.Ball.Offers

structure Model (ps : List Patch) (r : ℝ) (d : Table → ℝ) (F : Field) : Prop where
  rate : r ∈ Icc (0:ℝ) 1
  checks : ps.all Patch.check = true
  mass : coupled r ps (slices univ) = 1
  int : Integrable d tableLaw
  unit : (∫ x, d x ∂tableLaw) = 1
  exactness : Represents d F

open Threshold

theorem inner_model {p t : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1) :
    Model highPairs (interpolation p) (required h hq (tilt t ht)) (Chart.inner (bias p) t) :=
  ⟨parameter_bounds h hq,((Bool.and_eq_true _ _).mp high_check).1,covered_mass h hq,
    demand_integrable h hq _,Offers.demand_law h hq _,inner_rep h hq ht⟩

theorem outer_model {p t : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1) :
    Model outerPairs (Bridge.t p) (Bridge.needed h hq (tilt t ht)) (Chart.outer (bias p) t) :=
  ⟨Bridge.bounds h hq,((Bool.and_eq_true _ _).mp outer_check).1,Bridge.covered_mass h hq,
    Bridge.needed_int h hq _,Bridge.normalized h hq _,outer_rep h hq ht⟩

def UpperAt (ps : List Patch) (r : ℝ) (F : Field) (l δ : ℝ) :=
  ∃ (P : Panel) (x y : ℝ), x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧
    P.ratio x = r ∧ P.surface x y = F ∧ P.UpperTest ps l δ

def LowerAt (ps : List Patch) (r : ℝ) (F : Field) (δ : ℝ) :=
  ∃ (P : Panel) (x y : ℝ), x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧
    P.ratio x = r ∧ P.surface x y = F ∧ P.LowerTest ps δ

variable {ps : List Patch} {r l δ : ℝ} {F : Field} {d : Table → ℝ}
    (h : Model ps r d F) {E : Set Frame}

include h

theorem Model.upper (u : UpperAt ps r F l δ) (he : NorthSize.q E ∈ Icc l δ) :
    meets r ps d E := by
  obtain ⟨P,x,y,hx,hy,rfl,rfl,a⟩ := u
  exact a.holds hx hy h.rate h.checks h.int h.unit h.exactness he

theorem Model.lower (u : LowerAt ps r F δ) (he : 1-δ ≤ NorthSize.q E) :
    meets r ps d E := by
  obtain ⟨P,x,y,hx,hy,rfl,rfl,a⟩ := u
  exact a.holds hx hy h.rate h.checks h.int h.unit h.exactness h.mass he

end Chart
end
end N18.Interpolation.LabelLaw.Ball

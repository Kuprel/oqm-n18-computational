import N18.Radial.ChartMidSweep
import N18.Radial.ChartMidRun

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Site

def lower (dual : Bool) (a b : ℕ) := if dual then 1-massAt b else massAt a
def upper (dual : Bool) (a b : ℕ) := if dual then 1-massAt a else massAt b

/-- A single pair of sweeps covers the whole mass interval. -/
structure Certificate (w : Site) (a b : ℕ) (η : ℝ) {k m : ℕ}
    (F : Moment.Split 88 k m) (dual : Bool) (δ ε L R margin : ℝ) : Prop where
  valid : w.Valid
  incidence : F.q = qVec
  symmetric : ∀ i j, F.K i j = F.K j i
  kernel_error : 0 ≤ δ
  kernel_close : ∀ i j, |kernel w.r (patches w.outer) i j - F.K i j| ≤ δ
  model_error : 0 ≤ ε
  model_close : ∀ i j, |F.K i j - model F.U F.D F.q F.l i j| ≤ ε
  center : l1 F.b ≤ 16
  radius : Radius F.U F.b R L
  left : Sweeps w F dual (lower dual a b) R margin
  right : Sweeps w F dual (upper dual a b) R margin
  paid : 384*δ + 512*ε + η ≤ margin

variable {w : Site} {a b c k m : ℕ} {η δ ε L R margin : ℝ} {dual : Bool}
    {F : Moment.Split 88 k m}

theorem Certificate.check (h : Certificate w a b η F dual δ ε L R margin) :
    w.Check a b η := by
  refine ⟨h.valid,fun q hq => ?_⟩
  have hz : size dual q ∈ Icc (lower dual a b) (upper dual a b) := by
    cases dual
    · exact hq
    · exact ⟨sub_le_sub_left hq.2 _,sub_le_sub_left hq.1 _⟩
  exact certify hz h.incidence h.symmetric h.kernel_error h.kernel_close h.model_error
    h.model_close h.center h.radius (due_int h.valid) (ae_of_all _ fun _ => le_rfl)
    (by rw [due_unit h.valid,sub_self]) (h.left.valid h.valid) (h.right.valid h.valid) h.paid

theorem Check.merge (hl : w.Check a b η) (hr : w.Check b c η) : w.Check a c η := by
  obtain ⟨h,u⟩ := hl
  obtain ⟨_,v⟩ := hr
  refine ⟨h,fun q hq => ?_⟩
  rcases le_total q (massAt b) with e|e
  · exact u q ⟨hq.1,e⟩
  · exact v q ⟨e,hq.2⟩

end Site

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

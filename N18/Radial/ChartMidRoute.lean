import N18.Radial.ChartMidPlan

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)

namespace Whole

variable {G : Layout} {k m : ℕ}

def route (g : Geometry) (X : Quilt.Boxes G) (η : ℚ) (b : ℕ) :
    ℕ → List (Plan G k m) → Bool
  | a, [] => decide (a = b)
  | a, P::ps => decide (P.a = a) && accept g X η P &&
    (if ps.isEmpty then decide (P.b = b) else route g X η b P.b ps)

def execute (w : Site) (n : ℕ) (G : Layout) (η : ℚ) (a b : ℕ)
    (ps : List (Plan G k m)) :=
  let X := Quilt.sheet G w n
  !ps.isEmpty && Quilt.ready X && route (data w) X η b a ps

theorem route_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    (r : Quilt.ready (Quilt.sheet G w n)) {ps : List (Plan G k m)}
    {η : ℚ} {a b : ℕ} (hnil : !ps.isEmpty)
    (h : route (data w) (Quilt.sheet G w n) η b a ps) :
    w.Check a b η := by
  induction ps generalizing a with
  | nil => simp at hnil
  | cons P ps ih =>
    rw [route,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := accept_ok hw ht hn r h.1.2
    rw [← h.1.1]
    by_cases u : ps.isEmpty
    · rw [if_pos u,decide_eq_true_eq] at h
      rw [← h.2]
      exact e
    · rw [if_neg u] at h
      exact e.merge (ih (by simp [u]) h.2)

theorem execute_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    {ps : List (Plan G k m)} {η : ℚ} {a b : ℕ}
    (h : execute w n G η a b ps) : w.Check a b η := by
  simp only [execute,Bool.and_eq_true] at h
  exact route_ok hw ht hn h.1.2 h.1.1 h.2

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

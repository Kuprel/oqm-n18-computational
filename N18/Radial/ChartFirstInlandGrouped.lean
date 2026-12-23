import N18.Radial.ChartFirstInlandPreload

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Shared
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Inland.Arch (window)

open N18.Radial.TinyNative.Delta.Quick

open N18.Interpolation.LabelLaw.Ball.Offers

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

open Latitude.Dawn

structure Segment where
  tests : List Adaptive.Trial
  split : Bool

def panel (S : Input) (i j a b : ℕ) (m : Bool) (p : Segment) :=
  trial S i j a b m p.tests ||
    let h := (i+j)/2
    p.split && trial S i h a b m p.tests && trial S h j a b m p.tests

theorem panelLift {i j a b : ℕ} {m : Bool} {p : Segment}
    (h : panel (prepare m) i j a b m p = true) : Done a b i j := by
  simp only [panel,trial_eq,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h|⟨⟨_,h⟩,g⟩
  · exact PairedSolver.fastLift h
  exact across (PairedSolver.fastLift h) (PairedSolver.fastLift g)

abbrev Cut := ℕ × Segment

def assess (S : Input) (a b i : ℕ) (m : Bool) (base : Segment) : ℕ → List Cut → Bool
  | j,[] => panel S i j a b m base
  | j,x::xs => panel S x.1 j a b m x.2 && assess S a b i m base x.1 xs

def full (i j a b : ℕ) (m : Bool) (base : Segment) (xs : List Cut) :=
  assess (prepare m) a b i m base j xs

theorem fullLift {i j a b : ℕ} {m : Bool} {base : Segment} {xs : List Cut}
    (h : full i j a b m base xs = true) : Done a b i j := by
  unfold full at h
  induction xs generalizing j with
  | nil =>
    rw [assess] at h
    exact panelLift h
  | cons x xs ih =>
    rw [assess] at h
    obtain ⟨k,r⟩ := (Bool.and_eq_true ..).mp h
    exact across (ih r) (panelLift k)

end Chart.First.Inland.Shared
end
end N18.Interpolation.LabelLaw.Ball

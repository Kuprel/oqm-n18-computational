import N18.Radial.ChartTinyArchDock

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.AdaptiveEdge
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Quick Fleet
open First.Inland.Arch (window)
open Latitude.Dawn (Done above)

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Gate where
  frame : Tiny.Arch.Tide.Ready
  rates : PairedRates.Bundle

structure Trial where
  fan : Ribbon.Fan
  plan : SprayCheck.Plan
  credit : Values
  choices : List Prism.Profile
  path : List RunRow

structure Segment where
  tilt : ℕ
  tests : List Trial

def prepare (i j : ℕ) : Gate :=
  let x := Tiny.Arch.Tide.prepare (window i j false)
  ⟨x,PairedRates.prepare x.x.desk.rates⟩

def check (i j a b : ℕ) (g : Gate) (z : Trial) :=
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    Tiny.Arch.Tide.Dock.scan z.fan (window i j false) z.plan z.credit z.choices
      (1000000-(a:ℚ)) g.frame g.rates (1000000-(b:ℚ)) z.path

theorem accepted {i j a b : ℕ} {z : Trial}
    (h : check i j a b (prepare i j) z = true) : Done a b i j := by
  apply Tiny.Arch.Tide.Dock.lift z.fan z.plan z.credit z.choices (ss:=z.path)
  exact h

def sweep (i j a : ℕ) (g : Gate) : ℕ → List Segment → Bool
  | _, [] => false
  | b, z::zs =>
    z.tests.any (check i j z.tilt b g) &&
      (decide (z.tilt = a) || sweep i j a g z.tilt zs)

def verify (i j a b : ℕ) (zs : List Segment) :=
  sweep i j a (prepare i j) b zs

theorem lift {i j a b : ℕ} {zs : List Segment}
    (h : verify i j a b zs = true) : Done a b i j := by
  induction zs generalizing b with
  | nil => simp [verify,sweep] at h
  | cons z zs ih =>
    rw [verify,sweep] at h
    obtain ⟨v,w⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨_,_,pass⟩ := List.any_eq_true.mp v
    have d : Done z.tilt b i j := accepted pass
    rcases (Bool.or_eq_true ..).mp w with e|e
    · have eq : z.tilt = a := of_decide_eq_true e
      rw [eq] at d
      intro p t E hp hq ht
      exact d hp hq ht
    intro p t E hp hq ht
    exact above (ih e) d hp hq ht

end Chart.First.Inland.AdaptiveEdge
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartFirstInlandPledgedRank
import N18.Radial.ChartFirstInlandFerry

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Tack
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Tiny.Arch.Fleet

def bid (V : Cells) (v : TinyNative.Vec) (a w : Values) (js : Cached.Bookings)
    (f : Shelf ℤ) (r : Values) (q : Prism.Profile) :=
  if q.pieces.isEmpty then schurTest V w (Propel.spin V w r) r
  else
    let b := Prism.diagonal V w r q.base
    let M := Offset.candidate V w r b
    every (fun i => decide (0 < TinyNative.Delta.entry w i ∧ 0 < TinyNative.Delta.entry r i)) &&
      Midpoint.Fast.certify V v M w r (Reuse.tables js f w M.D a) q.pieces

def nominate (U L R : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Prism.Profile) :=
  let w := Sail.steps U a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  bid L v a w js f r q && bid R v a w js f r q

def Witness (V : Cells) (v : TinyNative.Vec) (a : Values) (ys : List TinyNative.Delta.Block) :=
  ∃ w : Values,
    (∃ p, schurTest V w p (Reserve.charges a ys w) = true) ∨
    (∃ b ss, Midpoint.ready V v a ys w b ss = true)

theorem witnessed {U L R V : Cells} {v : TinyNative.Vec} {a : Values}
    {ys : List TinyNative.Delta.Block} {n : ℕ} {q : Prism.Profile}
    (hv : V = L ∨ V = R) (e : nominate U L R v a ys n q = true) : Witness V v a ys := by
  let w := Sail.steps U a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  have h : bid V v a w js f r q = true := by
    unfold nominate at e
    rcases hv with rfl|rfl
    · exact ((Bool.and_eq_true ..).mp e).1
    exact ((Bool.and_eq_true ..).mp e).2
  refine ⟨w,?_⟩
  unfold bid at h
  split at h
  · have hr : r = Reserve.charges a ys w := by simp only [r,f,js,assigned_eq,awards_eq]
    refine Or.inl ⟨Propel.spin V w r,?_⟩
    rw [← hr]; exact h
  refine Or.inr ⟨Prism.diagonal V w r q.base,q.pieces,?_⟩
  rw [← center_ready]
  exact h

def single (U V : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Prism.Profile) :=
  let w := Sail.steps U a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  bid V v a w js f r q

abbrev Choice := Prism.Profile × Option Prism.Profile

def select (U L R : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Choice) :=
  match q.2 with
  | none => nominate U L R v a ys n q.1
  | some z => single U L v a ys n q.1 && single U R v a ys n z

theorem single_sound {U V : Cells} {v : TinyNative.Vec} {a : Values}
    {ys : List TinyNative.Delta.Block} {n : ℕ} {q : Prism.Profile}
    (e : single U V v a ys n q = true) : Witness V v a ys := by
  apply witnessed (U:=U) (L:=V) (R:=V) (q:=q) (n:=n) (Or.inl rfl)
  exact (Bool.and_eq_true ..).mpr ⟨e,e⟩

theorem select_sound {U L R V : Cells} {v : TinyNative.Vec} {a : Values}
    {ys : List TinyNative.Delta.Block} {n : ℕ} {q : Choice}
    (hv : V = L ∨ V = R) (e : select U L R v a ys n q = true) : Witness V v a ys := by
  unfold select at e
  split at e
  · exact witnessed hv e
  obtain ⟨left,right⟩ := (Bool.and_eq_true ..).mp e
  rcases hv with rfl|rfl
  · exact single_sound left
  exact single_sound right

end Chart.First.Inland.Tack
end
end N18.Interpolation.LabelLaw.Ball

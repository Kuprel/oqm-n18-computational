import N18.Radial.ChartFirstInlandCove
import N18.Radial.ChartTinyDeltaHavenProof
import N18.Radial.ChartTinyDeltaMoorProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Spire
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


open Latitude.Dawn

open TackBatch (Setup)
open Tack (Choice)


def blank (q : Prism.Profile) := { q with pieces := [] }

def forms (q : Choice) : List Choice :=
  match q.2 with
  | some _ => [q]
  | none =>
    let z := blank q.1
    [(z,some z),(z,some q.1),(q.1,some z),(q.1,some q.1)]

def options (qs : List Choice) := qs.flatMap forms

def offer (U L R : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Choice) :=
  match q.2 with
  | some _ => QuayBatch.select U L R v a ys n q
  | none =>
    let w := Ketch.steps U a ys n q.1.warm
    let js := Transit.arrange ys w
    let f := Cached.balances js a
    let r := Cached.quotes f
    let atPoint := fun V =>
      QuayBatch.bid V v a w js f r (blank q.1) || QuayBatch.bid V v a w js f r q.1
    atPoint L && atPoint R

private theorem combine (p q r s : Bool) :
    ((p || q) && (r || s)) = ((p && r) || ((p && s) || ((q && r) || (q && s)))) := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

theorem offer_eq (U L R : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Choice) :
    offer U L R v a ys n q = (forms q).any (QuayBatch.select U L R v a ys n) := by
  rcases q with ⟨q,u⟩
  cases u
  · simp only [offer,forms,List.any_cons,List.any_nil,Bool.or_false,
      QuayBatch.select,QuayBatch.single,combine]
    rfl
  simp only [offer,forms,List.any_cons,List.any_nil,Bool.or_false]

theorem options_eq (U L R : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (qs : List Choice) :
    qs.any (offer U L R v a ys n) = (options qs).any (QuayBatch.select U L R v a ys n) := by
  unfold options
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.any_cons,offer_eq,ih,List.flatMap_cons,List.any_append]

end Chart.First.Inland.Spire
end
end N18.Interpolation.LabelLaw.Ball

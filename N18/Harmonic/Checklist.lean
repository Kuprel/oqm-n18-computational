import N18.Harmonic.Interval
/-!
# An executable statement of the finite premises

A batch consists of a pair of grids and a chain of bias vertices.
Each vertex supplies an allocation and a price table. A step also
checks the inequalities that extend to the full closed interval
between its two vertices.

The theorem from this single Boolean test to the simulation uses
only the standard axioms. The numerical proofs are imported later.
-/
namespace N18.Harmonic

structure Node where
  law : Law
  prices : String
  levels : String

structure Batch where
  mode : Bool
  small : Grid
  large : Grid
  curve : Tiny.Curve
  threshold : ℕ
  first : Node
  middle : List Node
  last : Node

namespace Batch
variable (B : Batch)

def vertex (x : Node) :=
  Law.check B.mode x.law && equator B.small x.prices &&
  Packet.checkHigh x.law B.large B.threshold x.levels &&
  Tiny.checkLow B.curve x.law B.small B.threshold x.prices

def step (x y : Node) :=
  biasPair x.law y.law && Shield.protect B.mode x.law y.law B.small x.prices y.prices &&
  B.vertex y

def path (x : Node) : List Node → Bool
  | [] => B.step x B.last
  | y :: ys => B.step x y && path y ys

def check (a b : ℕ) : Bool :=
  layout B.small && layout B.large && B.small.lon.all B.curve.check &&
  angleCheck B.mode B.small.lon && angleCheck B.mode B.large.lon &&
  decide (0 < B.threshold) && decide (B.first.law.c = a) && decide (B.last.law.c = b) &&
  B.vertex B.first && B.path B.first B.middle

variable {B} {x y : Node} {a b : ℕ}

theorem at_node (h : MeshPair B.mode B.small B.large B.curve)
    (hv : B.vertex x = true) :
    AtVertex B.mode B.small B.large B.threshold x.law.c x.law x.prices := by
  simp only [vertex,Bool.and_eq_true] at hv
  exact at_vertex h hv.1.1.1 rfl hv.1.1.2 hv.1.2 hv.2

theorem one_step (h : MeshPair B.mode B.small B.large B.curve)
    (hd : 0 < B.threshold) (hx : B.vertex x = true) (hs : B.step x y = true) :
    Covers x.law.c y.law.c ∧ B.vertex y = true := by
  simp only [step,Bool.and_eq_true] at hs
  exact ⟨h.covers hd (at_node h hx) (at_node h hs.2) hs.1.1 hs.1.2,hs.2⟩

theorem all_steps (h : MeshPair B.mode B.small B.large B.curve)
    (hd : 0 < B.threshold) {xs : List Node} (hx : B.vertex x = true)
    (hs : B.path x xs = true) : Covers x.law.c B.last.law.c := by
  induction xs generalizing x with
  | nil => exact (one_step h hd hx hs).1
  | cons y ys ih =>
    rw [path,Bool.and_eq_true] at hs
    obtain ⟨hc,hv⟩ := one_step h hd hx hs.1
    exact hc.join (ih hv hs.2)

theorem covers (h : B.check a b = true) : Covers a b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,hl⟩,hc⟩,ha⟩,hb⟩,hd⟩,rfl⟩,rfl⟩,hv⟩,hp⟩ := h
  exact all_steps (mesh_pair hs hl hc ha hb) hd hv hp

end Batch

structure Suite where
  part0 : Batch
  part1 : Batch
  part2 : Batch
  part3 : Batch
  part4 : Batch
  part5 : Batch

def Suite.check (s : Suite) : Bool :=
  s.part0.check 140000 145000 && s.part1.check 145000 150000 &&
  s.part2.check 150000 160000 && s.part3.check 160000 165000 &&
  s.part4.check 165000 170000 && s.part5.check 170000 180000

theorem Suite.covers {s : Suite} (h : s.check = true) : Covers 140000 180000 := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  exact (((((Batch.covers h₀).join (Batch.covers h₁)).join (Batch.covers h₂)).join
    (Batch.covers h₃)).join (Batch.covers h₄)).join (Batch.covers h₅)

#print axioms Suite.covers
end N18.Harmonic

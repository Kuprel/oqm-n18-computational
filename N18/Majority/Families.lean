import N18.Majority.TraceGrid
import N18.Majority.Habitat

/-! # The five rows contributed by a triple -/
noncomputable section
namespace N18.Majority
open Wheel

inductive Family where
  | lower | upper | center | side | top
deriving DecidableEq

open Family

def families := [lower,upper,center,side,top]

def Family.hat (z : Triple) : Family → Hat
  | lower => z.h₁
  | upper => z.h₂
  | center => z.h₃
  | side => z.h₄
  | top => z.h₅

def Family.weight : Family → ℝ
  | lower | side => 2/3
  | _ => 1/3

def Family.full : Family → Bool
  | side => true
  | _ => false

theorem Family.mem (k : Family) (z : Triple) : k.hat z ∈ tripleHats z := by
  cases k <;> simp [tripleHats,hat]

theorem Family.area {w : Window Triple} (k : Family) (a : AreaF w) :
    (k.hat w.point).weight = k.weight*w.area := by
  cases k <;> simp only [Family.hat,Family.weight,a.a,a.b,a.c,a.d,a.e] <;> ring

namespace TraceGrid
variable {m : ℕ} (l : TraceGrid m)

def charge (k : Family) (n : ℕ) : ℕ :=
  let a := atIndex l.book (forward (2*m) l.z.roll n)
  let b := atIndex l.book (back (2*m) l.z.roll n)
  let c := atIndex l.book n
  match k with
  | lower => (a.a+b.b+1)/2
  | upper => c.c
  | center => c.total
  | side => b.i
  | top => c.k

def scan (k : Family) (u : CircleIx m → ℝ) : Scan m :=
  ⟨l.rs,k.hat l.z,k.full,l.charge k,u⟩

def cost (k : Family) (i : CircleIx m) :=
  match k with
  | lower => ((l.entry (i+l.r)).a+(l.entry (i-l.r)).b+1)/2
  | upper => (l.entry i).c
  | center => (l.entry i).total
  | side => (l.entry (i-l.r)).i
  | top => (l.entry i).k

variable {l : TraceGrid m} [NeZero m] (q : l.Valid)
include q

theorem Valid.price (k : Family) (u : CircleIx m → ℝ) (i : CircleIx m) :
    (l.scan k u).fee i = l.cost k i := by
  cases k <;> simp only [scan,Scan.fee,charge,cost,entry,r,val_back i q.roll,val_forward]

theorem Valid.even {k : Family} (hk : k.full = false) (i : CircleIx m) :
    l.cost k (refl i) = l.cost k i := by
  cases k
  · simp only [cost,← refl_sub,← refl_add,q.reflect,Trace.mirror]
    rw [Nat.add_comm _ (l.entry (i+l.r)).a]
  · simp only [cost,q.reflect,Trace.mirror]
  · simp only [cost,q.reflect,Trace.total,Trace.mirror,add_comm]
  · contradiction
  · simp only [cost,q.reflect,Trace.mirror]

theorem Valid.fiveRows (s : Bool) (u : Family → CircleIx m → ℝ) :
    five l.v.law (l.v.tops l.z) l.e l.t (nodes l.rs) l.z =
      families.map fun k => ((l.scan k (u k)).strip s).row := by
  have e (k : Family) : ((l.scan k (u k)).strip s).row =
      chargeRow (k.hat l.z) (nodes l.rs) (rowLength m k.full) (l.charge k) :=
    Scan.row _ _ q.size
  simp only [families,List.map_cons,List.map_nil,e,five,count_nodes,q.size,Family.hat,
    rowLength,Family.full,Bool.false_eq_true,↓reduceIte,show 2*(2*m) = 4*m by ring]
  rfl

#print axioms Valid.fiveRows
end TraceGrid
end N18.Majority

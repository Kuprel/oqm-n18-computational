import N18.Radial.ChartFastField

namespace N18.Radial.Fast


def axisAt (a : Nat) : Axis :=
  (⟨a/6%22,Nat.mod_lt _ (by decide)⟩,decide (a%6 < 3),⟨a%3,Nat.mod_lt _ (by decide)⟩)

theorem number_lt (a : Axis) : number a < 132 := by
  rw [number,slotNumber]
  split <;> omega

namespace Sheet
variable {n : Nat}

def decode (v : Fin (n*132)) : Fin n × Axis :=
  (⟨v.val / 132,by omega⟩,axisAt (v.val%132))

def tabulate (f : Fin n → Axis → Int) : Sheet n :=
  ⟨Array.ofFn fun i : Fin (n*132) => f (decode i).1 (decode i).2,by simp⟩

def accumulate (D : Sheet n) (b : Bool) : Sheet n :=
  tabulate fun k a =>
    Fin.foldl n (fun z j =>
      z + (if j < k ∨ (j = k ∧ b = true) then D.atKey j a else 0)) 0

def passes (V W : Sheet n) :=
  let axes := (List.finRange 22).flatMap fun i => [true,false].flatMap fun b =>
      (List.finRange 3).map fun j => ((i,b,j) : Axis)
  (List.finRange n).all fun k =>
    axes.all fun a => decide (0 ≤ V.atKey k a ∧ W.atKey k a ≤ V.atKey k a)

end Sheet

def scale57 : Int := 144115188075855872

structure Market where
  table : Sheet 132
  rate : Sheet 1
  base : Sheet 1

namespace Market

variable (A : Market)

def key (i : Axis) := A.table.atKey ⟨number i,number_lt i⟩

def levels (x y : Int) : Sheet 1 :=
  Sheet.tabulate fun _ i => up (A.rate.atKey 0 i*x + A.base.atKey 0 i*y) scale57

def sumRow (f : Axis → Int) :=
  Fin.foldl 22 (fun a j => a + fold6 (fun s => f (j,s))) 0

def price (z : Sheet 1) (u : Axis → Int) (i : Axis) :=
  let k := A.key i
  min (up (sumRow fun j => (if j.1.val < 9 then k j else 0)*u j) scale57) (z.atKey 0 i) +
    up (sumRow fun j => (if j.1.val < 9 then 0 else k j)*u j) scale57

def actual {n : Nat} (D : Totals n) (q : Nat) : Sheet n :=
  let z := A.levels (up (q*scale57) 1000000 + D.spare) D.zero
  let left := D.booked.accumulate false
  let right := D.booked.accumulate true
  Sheet.tabulate fun k i => up (A.price z (right.atKey k) i + A.price z (left.atKey k) i) 2

end Market
end N18.Radial.Fast

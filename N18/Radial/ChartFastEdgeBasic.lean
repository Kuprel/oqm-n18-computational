import N18.Radial.ChartFastRowGroup
import N18.Radial.ChartFastEdges

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart

namespace Edges

theorem at_front (a b : Array Word) (f : Word → Word) (y : Word) (i : ℕ) (h : i < a.size) :
    (#[y] ++ a ++ b.map f)[1+i]? = a[i]? := by
  rw [Array.getElem?_append_left (by simp; omega),Array.getElem?_append_right (by simp)]
  simp

theorem at_back (a b : Array Word) (f : Word → Word) (y : Word) (i : ℕ) :
    (#[y] ++ a ++ b.map f)[1+a.size+i]? = b[i]?.map f := by
  rw [Array.getElem?_append_right (by simp)]
  simp

def Compiled.side (C : Compiled) (s : Bool) := if s then C.post else C.pre

structure Good (n : ℕ) (t : Tree) (C : Compiled) : Prop where
  len (s) : (C.side s).size = size n
  first (s) : (C.side s)[0]? = some C.val
  all (p : Route) : whole n p = true → t.run false p = C.val
  edge (s p i) : border s n p = some i → i < size n ∧ (C.side s)[i]? = some (t.run false p)
  correct (p : Route) : run t C.ix (mark n p) = t.run false p

theorem leaf_ok (v : Word) (a : List Word) :
    Good 0 (.leaf v a) ⟨v,#[v],#[v],.tip⟩ := by
  constructor
  · intro s; simp [Compiled.side,size]
  · intro s; simp [Compiled.side]
  · intro p h; simp [Tree.run]
  · intro s p i h
    cases p <;> simp [border] at h
    all_goals subst i; simp [Tree.run,size,Compiled.side]
  · intro p; rw [mark]; split <;> simp [run,Tree.run]

end Edges
end N18.Radial.Fast

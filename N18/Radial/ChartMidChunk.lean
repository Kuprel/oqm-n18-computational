import N18.Radial.ChartMidRoll

namespace N18.Radial.Fast.Refine.Latitude.Chunks

/-- Each entry tracks six cells. Carry beyond the fast range switches
to the ordinary arbitrary-precision representation for that entry. -/
inductive Chunk where
  | small (a b c d e f : UInt64)
  | big (a b c d e f : Int)

def get (v : @& Chunk) (i : Fin 6) : Int :=
  match v with
  | .small a b c d e f =>
    let x := match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
    x.toNat
  | .big a b c d e f =>
    match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

def slot (v : PriceRows.Block) (i : Fin 6) : UInt64 :=
  match i.val with | 0 => v.a | 1 => v.b | 2 => v.c | 3 => v.d | 4 => v.e | _ => v.f

@[inline] def product (m x : UInt64) :=
  quotient m x + (PriceRows.rem m x + 2199023255551) / 2199023255552

@[noinline] def wide (u : @& Chunk) (v : @& PriceRows.Block) (m : UInt64) :=
  Chunk.big (get u 0 + Posting.product m v.a) (get u 1 + Posting.product m v.b)
    (get u 2 + Posting.product m v.c) (get u 3 + Posting.product m v.d)
    (get u 4 + Posting.product m v.e) (get u 5 + Posting.product m v.f)

@[inline] def bump (u : @& Chunk) (v : @& PriceRows.Block) (m : UInt64) : Chunk :=
  match u with
  | .small a b c d e f =>
    let a' := a + product m v.a
    let b' := b + product m v.b
    let c' := c + product m v.c
    let d' := d + product m v.d
    let e' := e + product m v.e
    let f' := f + product m v.f
    if a ≤ a' ∧ b ≤ b' ∧ c ≤ c' ∧ d ≤ d' ∧ e ≤ e' ∧ f ≤ f' then
      .small a' b' c' d' e' f'
    else wide u v m
  | .big .. => wide u v m

structure Grid (n : Nat) where
  data : Array Chunk
  size : data.size = n * 22

variable {n : Nat}

def Grid.zero (n : Nat) : Grid n :=
  ⟨Array.replicate (n*22) (.small 0 0 0 0 0 0),by simp⟩

def Grid.read (p : Grid n) (k : Fin n) (j : Fin 22) :=
  p.data[k.val * 22 + j.val]'(by rw [p.size]; omega)

def Grid.scatter (p : Grid n) (k : Fin n) (j : Fin 22) (v : @& PriceRows.Block) (m : UInt64) :
    Grid n :=
  let i := k.val * 22 + j.val
  have h : i < p.data.size := by rw [p.size]; unfold i; omega
  ⟨p.data.set i (bump p.data[i] v m),by rw [Array.size_set,p.size]⟩

def Grid.expand (p : Grid n) : Sheet n :=
  ⟨Array.ofFn (fun i : Fin (n*132) =>
     get (p.data[i.val / 6]'(by rw [p.size]; omega)) ⟨i.val % 6, by omega⟩),by simp⟩

end N18.Radial.Fast.Refine.Latitude.Chunks

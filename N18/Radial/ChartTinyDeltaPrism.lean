import N18.Radial.ChartTinyDeltaLumen

namespace N18.Radial.TinyNative.Delta


namespace Prism
open Rank Quick Directed

structure Profile where
  warm : Values
  base : Values
  pieces : List Rank.Segment

structure Seed where
  p : Values
  T : Rat
  z : Rat

@[noinline] def seedOf (U : Cells) (w r b : Values) : Seed :=
  let a := Condensed.reduced U w r
  let t := create fun i => (1-entry b i) * entry w i / (2*entry r i)
  let V := fun i j => entry (entry a i) j +
    (if i.1.val < 9 ∧ i.1 = j.1 ∧ i.2.2 = j.2.2 then entry t i else 0)
  let p := perron V w r
  let y := contract V (create fun i => entry p i * entry r i)
  let T := sum fun i => entry p i * entry p i * entry w i * entry r i
  let z := heightPrice (create fun i => entry y i / (entry p i * entry w i))
  ⟨p,T,z⟩

/-- Approximate the change in the rank-one term under a constant diagonal
shift. The selected candidate is checked anew in the final test. -/
@[noinline] def estimate (h : Seed) (w r b : Values) (x : Rat) : Model :=
  let s := sqrtValue ((h.z-1-x+1/100000) / h.T)
  let D := create fun i =>
    (if i.1.val < 9 then entry b i + x else Condensed.fraction) * entry w i / entry r i
  let u := create fun i =>
    if i.1.val < 9 then toQ (s * entry h.p i * entry w i * scale).floor else 0
  ⟨D,u⟩

def seek (U : Cells) (h : Seed) (w r b : Values) : Nat → Int → Int → Int
  | 0,_,z => z
  | n+1,l,z =>
    let c := (l+z)/2
    let m := estimate h w r b ((c:Rat)/1000)
    if accepts U m.D m.u (factor U m.D m.u) then seek U h w r b n l c
    else seek U h w r b n (c+1) z

@[noinline] def diagonal (U : Cells) (w r b : Values) :=
  let y := seek U (seedOf U w r b) w r b 8 (-240) 270
  create fun i => entry b i + ((y:Rat)+1)/1000

def test (U : Cells) (v : Vec) (a : Values) (ys : List Block) (n : Nat) (q : Profile) :=
  let w := Sail.steps U a ys n q.warm
  let js := Ticks.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  let b := diagonal U w r q.base
  let M := Offset.candidate U w r b
  every (fun i => decide (0 < entry w i ∧ 0 < entry r i)) &&
    Midpoint.Fast.certify U v M w r (Reuse.tables js f w M.D a) q.pieces

def check (x : Wind) (a : Values) (j n : Nat) (qs : List Profile) :=
  let d := x.desk
  let ts := precompute d
  let p := (Glint.prepay x ts).active (contract d.kernel a)
  let vs := Lumen.stock d p ts
  let y := Split.late (contract d.kernel a)
  let ys := Sail.trim y ((Incremental.retainedClips d j vs).map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && every (fun i => decide (0 ≤ entry a i)) &&
    p.check && vs.all Quick.Clip.ok && checkBlocks ys &&
    qs.any (test d.kernel d.t a ys n)

end Prism
end N18.Radial.TinyNative.Delta

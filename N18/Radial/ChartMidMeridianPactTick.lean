import N18.Radial.ChartMidMeridianPactPrices

namespace N18.Radial.TinyNative.Delta.Meridian.Pact
open Shifted

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open Tally

@[noinline] def step (U : Cells) (bank : Mint.Board) (z : Ledger) (l r : Rat)
    (w : Axis → Rat) (s : Route.State) : Route.State :=
  let m := s.bound.get
  let p := Mint.quote bank m
  let a := Aside.step s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := refinePrices U z p.get u.get (Mint.quote bank u.get).get
  let z := Front.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (z.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),z.2,a.2⟩


theorem tick_ok  (U : Cells) (bank : Mint.Board) (z : Ledger) (l r : ℚ)
    (w : Axis → ℚ) (s : State) (h : Valid s) :
    Valid (tick U bank z l r w s) ∧
    view (tick U bank z l r w s) = step U bank z l r w (view s) := by
  let m := s.bound.get
  let p := (Mint.quote bank m).get
  let a := Recall.step s.aside p
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let y := Balance.pair (refinePrices U z p u.get (Mint.quote bank u.get).get).get w l r
  refine ⟨⟨Locker.valid_step y h.1,Recall.valid_step h.2 p⟩,?_⟩
  have round (q : Balance.Pair) := Locker.step_eq q h.1
  simp only [tick,view,step,← Recall.step_eq h.2 p,← round,p,m]


def advance (U : Cells) (bank : Mint.Board) (z : Ledger)
    (l r : Rat) (w : Axis → Rat) (s : Tally.State) : Nat → Tally.State × Bool
  | 0 => (s,false)
  | n+1 =>
    let a := advance U bank z l r w s n
    if a.2 then a else
      let b := tick U bank z l r w a.1
      (b,Conifer.stable a.1 b)

@[noinline] def run (U : Cells) (bank : Mint.Board) (z : Ledger)
    (l r : Rat) (w : Axis → Rat) (s : Tally.State) (n : Nat) :=
  let p := tabulate (Lantern.global [w])
  Tally.finish U l r p.get (advance U bank z l r p.get s n).1

end N18.Radial.TinyNative.Delta.Meridian.Pact

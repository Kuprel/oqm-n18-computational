import N18.Radial.ChartMidMeridianBill
import N18.Radial.ChartMidMeridianSpan
import N18.Radial.ChartLatitudeMeridianRoute

namespace N18.Radial.TinyNative.Delta.Meridian.Caravan
open Shifted Quick

@[noinline] def build (D : Key → Node) (g : Base) (r : Rates) (ss : List Fence)
    (ts : List Track) : Journal.Book :=
  let main := ss.flatMap fun s => (Quick.arcRow s.n).map (Journal.field D g r s.l s.u)
  ⟨main,Span.book D g r ts⟩

@[noinline] def step (t : Vec) (U : Cells) (l r : Rat)
    (w : Axis → Rat) (s : Route.State) : Route.State :=
  let m := s.bound.get
  let p := Vault.quotes t U m
  let a := Bill.step s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := Vault.quotes t U u.get
  let z := Front.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (z.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),z.2,a.2⟩

def loop (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → Rat) : Nat → Route.State
  | 0 => Route.start c b
  | n+1 => step t U b.left b.right w (loop t c U b w n)

@[noinline] def accept (t c : Vec) (U : Cells) (b : Balance.ListBook)
    (w : Axis → Rat) (n : Nat) :=
  Route.finish U b.left b.right w (loop t c U b w n)

end N18.Radial.TinyNative.Delta.Meridian.Caravan

import N18.Radial.ChartFirstInlandTruss
import N18.Radial.ChartFirstInlandSpire

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers

open Tiny.Arch
open Tiny.Pole N18.Radial.TinyNative.Delta

namespace Truss
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

open Ribbon (Fan tiles)
open First.Inland.Tack (Choice select)

open Tiny.Arch.Tide (matched matched_eq)

def fast (fan : Fan) (bundle : PairedRates.Bundle) (f : Tiny.Arch.Range) (x : TinyNative.Delta.Directed.Wind) (L R A B : Cells) (a : Values) (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let cache := Rise.board fan d
  let U := d.kernel
  let p := (matched x f cache L R).funded (contract U a)
  let layers := Loft.layers bundle d p cache
  let rs := Spray.view 0 layers
  let bs := Cloud.stock rs
  let zs := Spray.peel d j bs
  let ys := Sail.trim (Upfront.late (contract U a)) (zs.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes A && TinyNative.Cap.allowed d.nodes B &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && checkBlocks ys && qs.any (Spire.offer U A B d.t a ys n)

def swift (fan : Fan) (bundle : PairedRates.Bundle) (f : Tiny.Arch.Range) (x : TinyNative.Delta.Directed.Wind) (L R A B : Cells) (a : Values) (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let cache := Rise.board fan d
  let U := d.kernel
  let p := (Tiny.Arch.Tide.Dock.matched x f cache L R).funded (contract U a)
  let layers := Loft.layers bundle d p cache
  let rs := Spray.view 0 layers
  let bs := Cloud.stock rs
  let zs := Spray.peel d j bs
  let ys := Sail.trim (Upfront.late (contract U a)) (zs.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes A && TinyNative.Cap.allowed d.nodes B &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && checkBlocks ys && qs.any (Spire.offer U A B d.t a ys n)

theorem swift_eq (fan : Fan) (bundle : PairedRates.Bundle) (f : Tiny.Arch.Range) (x : TinyNative.Delta.Directed.Wind) (L R A B : Cells) (a : Values) (j n : ℕ) (qs : List Choice) :
    swift fan bundle f x L R A B a j n qs = fast fan bundle f x L R A B a j n qs := by
  simp only [swift,fast,Tiny.Arch.Tide.Dock.matched,matched,Haven.prepare_eq]

def check (fan : Fan) (f : Tiny.Arch.Range) (x : TinyNative.Delta.Directed.Wind) (L R A B : Cells)
    (a : Values) (j n : ℕ) (qs : List Choice) :=
  fast fan (PairedRates.prepare x.desk.rates) f x L R A B a j n qs

theorem fast_eq (fan : Fan) (f : Tiny.Arch.Range) (x : TinyNative.Delta.Directed.Wind) (L R A B : Cells)
    (a : Values) (j n : ℕ) (qs : List Choice) :
    fast fan (PairedRates.prepare x.desk.rates) f x L R A B a j n qs = check fan f x L R A B a j n qs := rfl

def slow (fan : Fan) (f : Tiny.Arch.Range) (x : TinyNative.Delta.Directed.Wind) (L R A B : Cells) (a : Values) (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let ts := d.lanes.flatMap (tiles fan)
  let U := d.kernel
  let p := (Floe.dominant (Tiny.Arch.Tide.charge d f ts L) (Tiny.Arch.Tide.charge d f ts R)).funded (contract U a)
  let bs := Rise.stock d p ts
  let zs := Quick.retainedClips d j bs
  let ys := (zs.map Clip.decode).map (Reserve.adjust (Upfront.late (contract U a)))
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes A && TinyNative.Cap.allowed d.nodes B &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && checkBlocks ys && (Spire.options qs).any (Tack.select U A B d.t a ys n)

theorem check_eq (fan : Fan) (f : Tiny.Arch.Range) (x : TinyNative.Delta.Directed.Wind) (L R A B : Cells) (a : Values) (j n : ℕ) (qs : List Choice) :
    check fan f x L R A B a j n qs = slow fan f x L R A B a j n qs := by
  simp only [check,fast,slow,Rise.view_eq,matched_eq,
    Rise.stock_eq,Spray.peel,Passage.retainedClips_eq,sail_trim,Spire.options_eq,QuayBatch.select_eq]

end Truss

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball

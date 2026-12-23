import N18.Radial.ChartTinyArchSurfRows
import N18.Radial.ChartTinyArchSaltGuard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed TinyNative.Delta.Quick Fleet Cap.FastCheck

def saltTested (d : Desk) (ts : List Parcel) (p : Arch.Directed.Pair) (zs : List Clip) :=
  ts.all (Signed.guard d.nodes d.rates d.frame p (Lee.cap d zs))

theorem salt_stock_eq (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) :
    Cloud.stock (Salt.rows d p (Fjord.board d.frame ts)) = stock d p ts := by
  simp only [Cloud.stock,Salt.rows,stock,Fjord.board,List.flatMap_map]
  exact congrArg (fun f => List.map f _) (funext Outline.pack_eq)

theorem salt_tested_eq (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) (zs : List Clip) :
    Cloud.tested d (Salt.rows d p (Fjord.board d.frame ts)) zs = saltTested d ts p zs := by
  simp only [Cloud.tested,Salt.rows,Fjord.board,List.all_map,Function.comp_def,
    saltTested]
  rfl

def saltCheck (ν : ℕ) (x : Wind) (a : Values) (j n : Nat) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Salt.board x.raw d.kernel).read
  let p := (Shade.prepared x.raw (panels d.nodes d.frame ts)).funded (contract H a)
  let bs := stock d p ts
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    saltTested d ts p (Incremental.retainedClips d j bs) && Upfront.fastValid H d.t a
      ((Quick.Incremental.retainedClips {d with kernel := H} (ν*j) (Quick.Incremental.retainedClips d j bs)).map Quick.Clip.decode) n z b ss

def saltSlow (ν : ℕ) (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :=
  let d := x.desk
  let ts := Quick.precompute d
  let H := (Salt.board x.raw d.kernel).read
  let ps := panels d.nodes d.frame ts
  let p := (Shade.prepared x.raw ps).funded (contract H a)
  let bs := stock d p ts
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed && TinyNative.Cap.allowed d.nodes H &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    bs.all Quick.Clip.ok &&
    saltTested d ts p (Quick.retainedClips d j bs) && Upfront.valid H d.t a ((Quick.retainedClips {d with kernel := H} (ν*j) (Quick.retainedClips d j bs)).map Quick.Clip.decode) n z b ss

theorem saltCheck_eq (ν : ℕ) (x : Wind) (a : Values) (j n : ℕ) (z b : Values) (ss : List Rank.Segment) :
    saltCheck ν x a j n z b ss = saltSlow ν x a j n z b ss := by
  simp only [saltCheck,saltSlow,
    Incremental.retainedClips_eq,
    Upfront.fastValid,Upfront.valid,sail_trim,sail_steps,center_ready]

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

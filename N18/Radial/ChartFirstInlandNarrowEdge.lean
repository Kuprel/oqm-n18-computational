import N18.Radial.ChartTinyArchNarrowCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.NarrowEdge
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Quick Fleet
open First.Inland.Arch (window)
open Latitude.Dawn (Done above)

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

open Tiny.Arch.Tide
open Ribbon (Fan)

def fast (fan : Fan) (h : Narrow.Arcs) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := Narrow.board fan h d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Dock.matched x f cache L R).funded (contract U a)
  let layers := Loft.layers bundle d p cache
  let rs := Spray.view v.start layers
  let bs := Cloud.stock rs
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := Spray.peel d j bs
  let zz := Spray.peel c v.turns zs
  let es := Spray.peel u v.finish zz
  let ys := Sail.trim (Upfront.late (contract U a)) (es.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Cloud.tested d rs zs &&
    Cloud.tested c (Spray.view v.stop layers) zz &&
    checkBlocks ys && qs.any (GustCheck.single U U d.t a ys n)


theorem fast_eq (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range)
    (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    fast fan (Narrow.build fan) bundle v f x L R a j n qs = Dock.fast fan bundle v f x L R a j n qs := by
  simp only [fast,Dock.fast,Narrow.board_eq]

section
variable (fan : Fan) (h : Narrow.Arcs) (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def scan (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && fast fan h bundle ν (C.slab a s.stop) y x.left x.right credit s.steps s.turns qs) &&
      scan b x bundle s.stop ss


theorem scan_eq (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) (a : ℚ) (ss : List RunRow) :
    scan fan (Narrow.build fan) C ν credit qs b x bundle a ss = Dock.scan fan C ν credit qs b x bundle a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [scan,Dock.scan,ih,fast_eq]

end

structure Gate where
  fan : Fan
  cache : Narrow.Arcs
  frame : Tiny.Arch.Tide.Ready
  rates : PairedRates.Bundle

structure Trial where
  plan : SprayCheck.Plan
  credit : Values
  choices : List Prism.Profile
  path : List RunRow

structure Segment where
  tilt : ℕ
  tests : List Trial

def build (fan : Fan) (i j : ℕ) : Gate :=
  let x := Tiny.Arch.Tide.prepare (window i j false)
  ⟨fan,Narrow.build fan,x,PairedRates.prepare x.x.desk.rates⟩

def check (i j a b : ℕ) (g : Gate) (z : Trial) :=
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    scan g.fan g.cache (window i j false) z.plan z.credit z.choices
      (1000000-(a:ℚ)) g.frame g.rates (1000000-(b:ℚ)) z.path

theorem accepted {fan : Fan} {i j a b : ℕ} {z : Trial}
    (h : check i j a b (build fan i j) z = true) : Done a b i j := by
  have eq := scan_eq fan (window i j false) z.plan z.credit z.choices
  apply Tiny.Arch.Tide.Dock.lift fan z.plan z.credit z.choices (ss:=z.path)
  simpa only [check,build,eq,Dock.verify,Dock.solves] using h

def sweep (i j a : ℕ) (g : Gate) : ℕ → List Segment → Bool
  | _, [] => false
  | b, z::zs =>
    z.tests.any (check i j z.tilt b g) &&
      (decide (z.tilt = a) || sweep i j a g z.tilt zs)

def verify (fan : Fan) (i j a b : ℕ) (zs : List Segment) :=
  sweep i j a (build fan i j) b zs

theorem lift (fan : Fan) {i j a b : ℕ} {zs : List Segment}
    (h : verify fan i j a b zs = true) : Done a b i j := by
  induction zs generalizing b with
  | nil => simp [verify,sweep] at h
  | cons z zs ih =>
    rw [verify,sweep] at h
    obtain ⟨v,w⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨_,_,pass⟩ := List.any_eq_true.mp v
    have d : Done z.tilt b i j := accepted pass
    rcases (Bool.or_eq_true ..).mp w with e|e
    · have eq : z.tilt = a := of_decide_eq_true e
      rw [eq] at d
      intro p t E hp hq ht
      exact d hp hq ht
    intro p t E hp hq ht
    exact above (ih e) d hp hq ht

end Chart.First.Inland.NarrowEdge
end
end N18.Interpolation.LabelLaw.Ball

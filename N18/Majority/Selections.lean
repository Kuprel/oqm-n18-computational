import N18.Majority.Admissible
import N18.Majority.Tapers

/-! # Fractions of arbitrary periodic cuts on the grid -/
noncomputable section
namespace N18.Majority
open Wheel Real
open Harmonic (Dir Tilt)

abbrev Test := ℝ → ℝ → ℝ

structure Admits (full : Bool) (f : Test) : Prop where
  range : ∀ x, UnitRange (f x)
  periodic : ∀ x, Function.Periodic (f x) (2*π)
  mirror : full = false → ∀ x θ, f x (-θ) = f x θ

structure Selection where
  north : Test
  partner : Family → Test

structure Selection.Ok (u : Selection) : Prop where
  north : Admits false u.north
  south : ∀ k : Family, Admits k.full (u.partner k)

variable {m n : ℕ} [NeZero m] [NeZero n]

def fraction {α : Type} (hm : 500 ≤ m) (w : Window α) (z : α → ℝ)
    (f : Test) (i : CircleIx m) := w.pick z fun x => tube hm i (f x)

theorem Admits.symmetric {α : Type} {w : Window α} {z : α → ℝ} {f : Test} {full : Bool}
    (a : Admits full f) (hw : w.Ok z) (hm : 500 ≤ m) :
    SymmetricShare full (fraction hm w z f) := by
  constructor
  · intro i
    have e := hw.bounds (f:=fun x => tube hm i (f x)) (fun x => Mean.unit _ (a.range x))
    exact ⟨e.1,e.2.1⟩
  · intro hf i
    unfold fraction
    simp only [tube_refl hm (a.periodic _),a.mirror hf]

theorem Window.mem {α : Type} {w : Window α} {z : α → ℝ} {xs : List α} {l : ℝ}
    (h : w ∈ windows z l xs) : w.point ∈ xs := by
  have k := List.mem_map_of_mem (f:=Window.point) h
  rwa [windows_points] at k

structure Design (m n : ℕ) where
  g : Spec
  b : Budget
  routes : Routes b g
  north : Compass.aligned m g.north = true
  south : Compass.aligned n g.south = true
  rule : Taper

namespace Design
variable (a : Design m n) (v : Vertex) (d : Dir) (u : Selection)

omit [NeZero m] [NeZero n] in
include a in
theorem hm : 500 ≤ m := (Compass.shape a.north).1
omit [NeZero m] [NeZero n] in
include a in
theorem hn : 500 ≤ n := (Compass.shape a.south).1

def traceAt (p : Triple) : TraceGrid n :=
  ⟨v.atTilt a.rule d.idx,p,marginTicks a.g,d.pt,a.g.south⟩

omit [NeZero m] [NeZero n] in
theorem traceValid {p : Triple} (hp : p ∈ a.g.ts) : (a.traceAt v d p).Valid := by
  have e := (Compass.shape a.south).2.2
  have h := roll_le a.routes.weights hp
  exact ⟨e,show p.roll ≤ 4*n by omega⟩

omit [NeZero m] [NeZero n] in
theorem traceSound {p : Triple} (hp : p ∈ a.g.ts) (hv : v.law.Sane) (hd : Bounded d.pt) :
    (a.traceAt v d p).Sound := by
  refine ⟨a.traceValid v d hp,⟨hv.c,hv.order,hv.bound⟩,hd,a.routes.southOk hp,a.south,?_⟩
  intro k
  exact Hat.good_span (partners_good a.routes.weights (k.hat p)
    (List.mem_flatMap.mpr ⟨p,hp,k.mem p⟩))

def shareN (w : Window North) := fraction a.hm w northY u.north
def shareF (w : Window Triple) (k : Family) := fraction a.hn w tripleY (u.partner k)

def lineN (w : Window North) :=
  northScan v.law d.pt w.point a.g.north (a.shareN u w)

def lineF (w : Window Triple) (k : Family) :=
  (a.traceAt v d w.point).scan k (a.shareF u w k)

def listN := (windowsN a.g).map fun w => (a.lineN v d u w).strip d.flip
def listF := (windowsF a.g).flatMap fun w =>
  families.map fun k => (a.lineF v d u w k).strip d.flip

variable {v d u}

omit [NeZero n] in
theorem lineN_ok (hv : v.law.Sane) (hd : Bounded d.pt) (hu : u.Ok)
    {w : Window North} (hw : w ∈ windowsN a.g) : (a.lineN v d u w).Ok := by
  have e := a.routes.north.window hw
  exact north_ok a.north (Hat.good_span (area_north a.routes.weights hw e).good)
    hv hd (a.routes.northOk (Window.mem hw)).ok (hu.north.symmetric e _)

omit [NeZero m] in
theorem lineF_ok (hv : v.law.Sane) (hd : Bounded d.pt) (hu : u.Ok)
    {w : Window Triple} (hw : w ∈ windowsF a.g) (k : Family) : (a.lineF v d u w k).Ok :=
  (a.traceSound v d (Window.mem hw) hv hd).ok k
    ((hu.south k).symmetric (a.routes.south.window hw) _)

theorem matches_rows (hv : v.law.Sane) (hd : Bounded d.pt) (hu : u.Ok) :
    Matches (v.atTilt a.rule d.idx) a.g d.pt (a.listN v d u) (a.listF v d u) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hl
    exact (a.lineN_ok hv hd hu hw).stripOk _
  · intro l hl
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact (a.lineF_ok hv hd hu hw k).stripOk _
  · unfold northern listN windowsN
    conv_lhs => rw [← windows_points northY 0 a.g.ns]
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro w _
    exact scan_north (Compass.shape a.north).2.2 v.law d.pt w.point _ _
  · unfold partners listF windowsF
    conv_lhs => rw [← windows_points tripleY 0 a.g.ts]
    rw [List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro w hw
    rw [List.map_map]
    exact (a.traceValid v d (Window.mem hw)).fiveRows d.flip (a.shareF u w)

#print axioms matches_rows
end Design
end N18.Majority

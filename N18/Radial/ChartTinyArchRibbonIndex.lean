import N18.Radial.ChartTinyArchGustRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Ribbon
open Quick

structure Fan where
  lead : ℕ
  middle : ℕ
  sides : ℕ
  off : ℕ

def root (n : ℕ) := min 4 n

def splitDepth (f : Fan) (b : Bool) (n i : ℕ) :=
  let k := if 7 ≤ i ∧ i < 9 then f.lead else if 5 ≤ i ∧ i < 11 then f.middle else f.sides
  if n < 7 then n - root n else n+1 - root n - (if b then k else min f.off k)

def choices (f : Fan) (b : Bool) (n : ℕ) :=
  (List.range (2 ^ root n)).flatMap fun i =>
    let r := splitDepth f b n i
    (List.range (2 ^ r)).map fun j => (root n + r,i * 2^r + j)

def marks (f : Fan) (b : Bool) (n : ℕ) :=
  (List.range (2 ^ root n)).flatMap fun i =>
    let r := splitDepth f b n i
    let a := (Surf.ring (root n + r)).toArray
    (List.range (2 ^ r)).map fun j =>
      let k := i * 2^r + j
      match a[k]? with
      | some w => w
      | none => TinyNative.Delta.arc (root n + r) k

def strip (f : Fan) (g : Base) (q : ℚ) (a : Corridor) :=
  a.spans.flatMap fun s =>
    let v := Ketch.start g q ⟨a.k,a.b,a.pos,TinyNative.Delta.arc 0 0⟩ s.l s.u
    (marks f a.b s.n).map fun w =>
      Ketch.tile g v ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩

def board (f : Fan) (d : Desk) :=
  d.lanes.flatMap (strip f d.frame (Fjord.stretch d.frame))

end Ribbon

namespace Ribbon
open Quick Tiny.Dyadic

set_option maxHeartbeats 600000

theorem refine {m i : ℕ} {u : ℝ} (h : u ∈ Icc (grid m i) (grid m (i+1))) (r : ℕ) :
    ∃ j < 2 ^ r, u ∈ Icc (grid (m+r) (i*2^r+j)) (grid (m+r) (i*2^r+j+1)) := by
  have hlo := (div_le_iff₀ (by positivity : (0:ℝ) < 2^m)).mp h.1
  have hhi := (le_div_iff₀ (by positivity : (0:ℝ) < 2^m)).mp h.2
  push_cast at hhi
  have hq : u*2^m-i ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith only [hlo,hhi]
  obtain ⟨j,hj,hj'⟩ := index r hq
  refine ⟨j,hj,?_,?_⟩
  · rw [grid,div_le_iff₀ (by positivity),pow_add]
    have hv := (div_le_iff₀ (by positivity : (0:ℝ) < 2^r)).mp hj'.1
    push_cast
    linarith only [hv]
  rw [grid,le_div_iff₀ (by positivity),pow_add]
  have hv := (le_div_iff₀ (by positivity : (0:ℝ) < 2^r)).mp hj'.2
  push_cast at hv ⊢
  linarith only [hv]

theorem inside {m i r j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ r) :
    i * 2^r + j < 2 ^ (m+r) := by
  rw [pow_add]
  have he := Nat.mul_le_mul_right (2^r) hi
  rw [Nat.succ_mul] at he
  exact lt_of_lt_of_le (Nat.add_lt_add_left hj _) he

theorem good {f : Fan} {b : Bool} {n : ℕ} {v : ℕ × ℕ}
    (h : v ∈ choices f b n) : v.2 < 2 ^ v.1 := by
  obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
  exact inside (List.mem_range.mp hi) (List.mem_range.mp hj)

theorem hit (f : Fan) (b : Bool) (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ v ∈ choices f b n, u ∈ Icc (grid v.1 v.2) (grid v.1 (v.2+1)) := by
  obtain ⟨i,hi,hv⟩ := index (root n) hu
  obtain ⟨j,hj,e⟩ := refine hv (splitDepth f b n i)
  exact ⟨_,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
    ⟨j,List.mem_range.mpr hj,rfl⟩⟩,e⟩

end Ribbon

namespace Ribbon
open Quick

theorem read_at (n j : ℕ) :
    (match (Surf.ring n).toArray[j]? with
    | some a => a
    | none => TinyNative.Delta.arc n j) = TinyNative.Delta.arc n j := by
  rw [Fleet.ring_eq,Fleet.arcs_eq,arcRow,List.getElem?_toArray,List.getElem?_map]
  by_cases h : j < 2^n
  · simp [h]
  simp [h]

theorem marks_eq (f : Fan) (b : Bool) (n : ℕ) :
    marks f b n = (choices f b n).map (fun v => TinyNative.Delta.arc v.1 v.2) := by
  simp only [marks,choices,List.map_flatMap,List.map_map,Function.comp_def,read_at]

def tiles (f : Fan) (g : Corridor) :=
  g.spans.flatMap fun s =>
    (choices f g.b s.n).map fun v =>
      Parcel.mk ⟨g.k,g.b,g.pos,TinyNative.Delta.arc v.1 v.2⟩ s.l s.u

theorem strip_eq (f : Fan) (g : Base) (q : ℚ) (a : Corridor) :
    strip f g q a = (tiles f a).map (Fjord.tile q g) := by
  have h (s : Fence) (w : Arc) :
      Ketch.tile g (Ketch.start g q ⟨a.k,a.b,a.pos,TinyNative.Delta.arc 0 0⟩ s.l s.u) ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩ =
        Fjord.tile q g ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩ :=
    Ketch.tile_eq g q ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩
  simp only [strip,tiles,marks_eq,List.map_flatMap,List.map_map,Function.comp_def,h]

theorem board_eq (f : Fan) (d : Desk) :
    board f d = Fjord.board d.frame (d.lanes.flatMap (tiles f)) := by
  simp only [board,Fjord.board,List.map_flatMap,funext (strip_eq _ _ _)]

end Ribbon

namespace Ribbon
open Floe

def panels (f : Fan) (P : Route) : List Plot :=
  Ring.all.flatMap fun w => (P w).flatMap fun s =>
    (choices f w.b s.n).map fun v => Plot.mk ⟨w,v.1,v.2⟩ s.l s.u

theorem tiles_eq (f : Fan) (P : Route) :
    (corridors P).flatMap (tiles f) = (panels f P).map parcel := by
  simp only [corridors,panels,tiles,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  rfl

theorem panel_ok {f : Fan} {P : Route} (h : usable P = true) {p : Plot} (hp : p ∈ panels f P) :
    p.b.good ∧ 0 ≤ p.l ∧ p.l < p.u := by
  obtain ⟨w,hw,hv⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,hk⟩ := List.mem_flatMap.mp hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  exact ⟨good hj,reaches_mem (List.all_eq_true.mp h w hw) le_rfl hs⟩

def rejected (f : Fan) (T : Tilt) (g : Base) (q : ℚ) (P : Route) :=
  merge (panels f P) fun y => Floe.discard T g q y.b y.l y.u

def alive (f : Fan) (T : Tilt) (g : Base) (q : ℚ) (P : Route) :=
  merge (panels f P) fun y => Floe.active T g q y.b y.l y.u

theorem omit_meas (f : Fan) (T : Tilt) (g : Base) (q : ℚ) (P : Route) :
    MeasurableSet (rejected f T g q P) := merge_meas (fun _ _ => piece_meas ..)

theorem omit_partner {f : Fan} {T : Tilt} {g : Base} {q : ℚ} {P : Route} {x : Table}
    (hx : x ∈ rejected f T g q P) : ¬ primary x := by
  obtain ⟨y,_,hy⟩ := hx
  change x ∈ Floe.discard T g q y.b y.l y.u at hy
  apply y.b.sector.other _ hy.1
  intro hn
  rw [Floe.discard,Floe.splitY,if_pos ((north_iff y.b).mpr hn)] at hy
  exact (piece_lt hy).not_ge hy.1.2.1.2

theorem full (f : Fan) (T : Tilt) {q : ℚ} (hq : 1 ≤ q) {P : Route} (h : usable P = true) :
    ∀ᵐ x ∂tableLaw, ∃ p ∈ panels f P, x ∈ piece T p.b (Floe.factor q (directions p.b)*p.l)
      (Floe.factor q (directions p.b)*p.u) := by
  filter_upwards [no_roots T] with x hx
  obtain ⟨w,hw,he,hy⟩ := Ring.cover T x
  let a := Floe.factor q (directions ⟨w,0,0⟩)
  have h₁ : 1 ≤ (a:ℝ) := by
    have hz : 1 ≤ a := by unfold a Floe.factor; split <;> first | exact hq | exact le_rfl
    exact_mod_cast hz
  have ha := zero_lt_one.trans_le h₁
  have hy' := lt_of_le_of_ne hy.1 (hx w hw).symm
  have h' : w.y T x.1.1 / a ∈ Ioc ((0:ℚ):ℝ) w.span := by
    rw [Rat.cast_zero]
    exact ⟨div_pos hy' ha,(div_le_self hy.1 h₁).trans hy.2⟩
  obtain ⟨s,hs,hv⟩ := reaches_hit (List.all_eq_true.mp h w hw) h'
  obtain ⟨j,hj,hθ⟩ := hit f w.b s.n (rect_range T.rot x.1.1).2
  have hl : ((a*s.l:ℚ):ℝ) < w.y T x.1.1 := by
    rw [Rat.cast_mul,mul_comm]
    exact (lt_div_iff₀ ha).mp hv.1
  have hu : w.y T x.1.1 ≤ ((a*s.u:ℚ):ℝ) := by
    rw [Rat.cast_mul,mul_comm]
    exact (div_le_iff₀ ha).mp hv.2
  refine ⟨⟨⟨w,j.1,j.2⟩,s.l,s.u⟩,List.mem_flatMap.mpr ⟨w,hw,List.mem_flatMap.mpr
    ⟨s,hs,List.mem_map.mpr ⟨j,hj,rfl⟩⟩⟩,
    piece_mem ⟨?_,⟨hl.le,hu⟩,hθ⟩ hl⟩
  exact congrArg (fun z : Table => (z.1.2,z.2)) he

end Ribbon

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchRiseActive
import N18.Radial.ChartTinyArchRiseRange

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Arch.Directed Arch.Skewed
open Floe (Dilation Account)
open Ribbon (Fan tiles tiles_eq panel_ok panels rejected)

def alive (f : Fan) (T : Tilt) (g : Base) (q : ℚ) (P : Route) :=
  merge (panels f P) fun y => space T g q y.b y.l y.u

theorem split_point {T : Tilt} {g : Base} {q : ℚ} {y : Plot} {x : Table}
    (hx : x ∈ piece T y.b (q*y.l) (q*y.u))
    (hr : x ∉ Floe.discard T g q y.b y.l y.u) : x ∈ space T g q y.b y.l y.u := by
  exact (piece_split (f := q*Floe.splitY g (directions y.b) y.l y.u) hx).resolve_left hr

variable {fan : Fan} {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {p p' : Arch.Directed.Pair} {q : ℚ} {P : Route}
    {A : Set Table}

theorem activeFull (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true)
    (hp : p.check = true)
    (hv : checkBlocks (((corridors P).flatMap (tiles fan)).flatMap (Rise.retainAt Native.table r g p)) = true) :
    Cover (fees q (Arch.Directed.net Q p')) (regular (alive fan Q.T g q P))
      (lengthen q (((corridors P).flatMap (tiles fan)).flatMap (Rise.retainAt Native.table r g p))) := by
  rw [tiles_eq,List.flatMap_map] at hv ⊢
  rw [lengthen,List.map_flatMap]
  refine merge_cover (F := fun y => space Q.T g q y.b y.l y.u) ?_
  intro y hy
  obtain ⟨hb,hl,hu⟩ := panel_ok ok hy
  exact Rise.active_cover (y := y) h d hd k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))

theorem cover (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true)
    (hp : p.check = true)
    (hv : checkBlocks (((corridors P).flatMap (tiles fan)).flatMap (Rise.retainAt Native.table r g p)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ rejected fan Q.T g q P) :
    Seen q (Arch.Directed.net Q p') A
      (((corridors P).flatMap (tiles fan)).flatMap (Rise.retainAt Native.table r g p)) := by
  refine ⟨_,activeFull h d hd k ok hp hv,?_⟩
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (full fan Q.T d.one ok),ae_restrict_of_ae Mesh.almost] with x hx hp hR
  obtain ⟨y,hy,hx'⟩ := hp
  exact ⟨⟨y,hy,split_point (T := Q.T) (y := y) hx' (fun h => sub x hx ⟨y,hy,h⟩)⟩,hR⟩

theorem shelter {s : ℚ} {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {p p' : Arch.Directed.Pair} {q : ℚ} {P : Route} {A : Set Table} {v : Values}
    (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true) (hp : p.check = true)
    (hv : checkBlocks (((corridors P).flatMap (tiles fan)).flatMap (Rise.retainAt Native.table r g p)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ rejected fan Q.T g q P)
    (hg : ((corridors P).flatMap (tiles fan)).all (Rise.guard s Native.table r g p v) = true)
    (ha : ∀ x ∈ A, fees q (Arch.Directed.net Q p') x ≤ bill mark (vector v) x) :
    ∀ᵐ x ∂tableLaw.restrict A, sheltered s x := by
  rw [tiles_eq,List.flatMap_map] at hv
  rw [tiles_eq] at hg
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (full fan Q.T d.one ok),ae_restrict_of_ae Mesh.almost] with x hx hP hR
  obtain ⟨y,hy,hx'⟩ := hP
  obtain ⟨hb,hl,hu⟩ := panel_ok ok hy
  have test := List.all_eq_true.mp hg (parcel y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
  rw [Rise.guard,Bool.or_eq_true] at test
  rcases test with lt|eq
  · exact Rise.fixed_sign (y := y) h d hb hl hu hx' hR lt
  have g' := Rise.active_cover (y := y) h d hd k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))
  have a := split_point (T := Q.T) (g := g) (q := q) (y := y) hx' (fun h => sub x hx ⟨y,hy,h⟩)
  have gt := g'.trimmed v
  have e : sift (Rise.retainAt Native.table r g p (parcel y)) v = [] :=
    List.isEmpty_iff.mp eq
  rw [Rise.trim,e] at gt
  cases gt with
  | nil h => exact (h ⟨⟨a,hR⟩,ha x hx⟩).elim

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyDeltaStorm
import N18.Radial.ChartTinyArchRainGuard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace StormProof
open Skewed
open RainProof (bend toll margin young curve_eq curve_sq curve_le)
set_option maxRecDepth 4500
set_option maxHeartbeats 600000

def edge (k : Fin 22) : ℝ := Storm.shift k

theorem delta_ok : ∀ k : Fin 22,
    0 ≤ Storm.delta k ∧ (Storm.delta k = 0 ∨ Rain.shift k = 0) := by
  decide +kernel

theorem cover {R : Frame} {k : Fin 22} (h : Interior R) (hx : Phase.x R ≤ edge k) :
    shade (Storm.delta k) R ≤ |Phase.x R| ∧
    (0 ≤ Phase.x R → shade (Storm.delta k) R ≤ 3/2 * (RainProof.edge k)^2) ∧
    Phase.x R ≤ RainProof.edge k := by
  obtain ⟨hd,hh⟩ := delta_ok k
  have hnn : (0:ℝ) ≤ Storm.delta k := Rat.cast_nonneg.mpr hd
  change Phase.x R ≤ ((Rain.shift k-Storm.delta k:ℚ):ℝ) at hx
  rw [Rat.cast_sub] at hx
  have hx' : Phase.x R ≤ RainProof.edge k := hx.trans (sub_le_self _ hnn)
  refine ⟨?_,?_,hx'⟩
  · rcases hh with e|e
    · rw [e,curve_eq h]
      exact curve_le _
    rw [e,Rat.cast_zero] at hx
    exact (shade_le h hd (by linarith only [hx])).trans (neg_le_abs _)
  intro hp
  have ez : Storm.delta k = 0 := by
    rcases hh with e|e
    · exact e
    rw [e,Rat.cast_zero] at hx
    exact le_antisymm (Rat.cast_nonpos.mp (by linarith only [hp,hx] : (Storm.delta k:ℝ) ≤ 0)) hd
  rw [ez,curve_eq h]
  exact (curve_sq _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hx' 2) (by norm_num))

theorem one_side {R S : Frame} {k l : Fin 22}
    (hR : Interior R) (hS : Interior S)
    (hr : Phase.x R ≤ edge k) (hs : Phase.x S ≤ edge l) (ha : 0 ≤ Phase.x R) :
    shade (Storm.delta k) R * shade (Storm.delta l) S - Phase.x R*Phase.x S ≤
      bend k * Phase.x S ^ 2 + toll k := by
  obtain ⟨_,h₀,hx⟩ := cover hR hr
  have h₁ := mul_le_mul (h₀ ha) (cover hS hs).1
    (shade_nn (delta_ok l).1 S) (by positivity)
  have h₃ := (mul_le_mul_of_nonneg_left (neg_le_abs (Phase.x S)) ha).trans
    (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have e := young k |Phase.x S|
  rw [RainProof.factor,sq_abs] at e
  linarith only [h₁,h₃,e]

theorem product {R S : Frame} {k l : Fin 22}
    (hR : Interior R) (hS : Interior S)
    (hr : Phase.x R ≤ edge k) (hs : Phase.x S ≤ edge l) :
    shade (Storm.delta k) R * shade (Storm.delta l) S -
      (bend k * Phase.x S ^ 2 + bend l * Phase.x R ^ 2 + max (toll k) (toll l)) ≤
      Phase.x R * Phase.x S := by
  have a := margin k
  have b := margin l
  have u := mul_nonneg a.2.1 (sq_nonneg (Phase.x S))
  have v := mul_nonneg b.2.1 (sq_nonneg (Phase.x R))
  have h := le_max_left (toll k) (toll l)
  rcases le_total 0 (Phase.x R) with e|e
  · linarith only [one_side hR hS hr hs e,v,h]
  rcases le_total 0 (Phase.x S) with f|f
  · linarith only [one_side hS hR hs hr f,u,le_max_right (toll k) (toll l)]
  have g := mul_le_mul (cover hR hr).1 (cover hS hs).1
    (shade_nn (delta_ok l).1 S) (abs_nonneg _)
  rw [abs_of_nonpos e,abs_of_nonpos f,neg_mul_neg] at g
  linarith only [g,a.2.2.2.1,u,v,h]

open Finset

def floorAt (k l : Fin 22) (i j : Fin 3) : ℝ :=
  w (Storm.delta k) i * w (Storm.delta l) j - (bend k * j.val/2 + bend l * i.val/2 + max (toll k) (toll l))

def level (R : Frame) := ∑ i : Fin 3, Phase.widths R i * i.val / 2

theorem avg_floor (k l : Fin 22) (R S : Frame) :
    Phase.average R S (floorAt k l) =
      shade (Storm.delta k) R * shade (Storm.delta l) S - (bend k*level S + bend l*level R + max (toll k) (toll l)) := by
  have e (i j : Fin 3) : Phase.widths R i * Phase.widths S j * floorAt k l i j =
      (Phase.widths R i * w (Storm.delta k) i) * (Phase.widths S j * w (Storm.delta l) j) -
      (bend k * (Phase.widths R i * (Phase.widths S j * j.val / 2)) +
       bend l * ((Phase.widths R i * i.val / 2) * Phase.widths S j) +
       max (toll k) (toll l) * (Phase.widths R i * Phase.widths S j)) := by
    unfold floorAt
    ring
  simp only [Phase.average,e,sum_add_distrib,sum_sub_distrib,← mul_sum,
    Phase.widths_one,mul_one]
  unfold shade level
  rw [← sum_mul,← sum_mul,Phase.widths_one,one_mul]

theorem lower_bound {R S : Frame} {k l : Fin 22}
    (hR : Interior R) (hS : Interior S)
    (hr : Phase.x R ≤ edge k) (hs : Phase.x S ≤ edge l) :
    Phase.average R S (floorAt k l) ≤ Phase.x R * Phase.x S := by
  rw [avg_floor]
  refine le_trans ?_ (product hR hS hr hs)
  exact sub_le_sub le_rfl (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Arch.Orbit.first_moment S) (margin k).2.1)
    (mul_le_mul_of_nonneg_left (Arch.Orbit.first_moment R) (margin l).2.1)) le_rfl)

end StormProof

end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace StormProof
open RainProof (bend toll margin)
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Finset

def mix (a b x : ℝ) := ((1+x)*a + (1-x)*b)/2

def envelope (k l : Fin 22) (a b : ℝ) (i j : Fin 3) :=
  max (mix a b (floorAt k l i j)) (mix a b (Arch.Orbit.share i j))

theorem mixed (R S : Frame) (a b : ℝ) (f : Fin 3 → Fin 3 → ℝ) :
    mix a b (Phase.average R S f) =
      Phase.average R S (fun i j => mix a b (f i j)) := by
  have e (i j : Fin 3) :
      Phase.widths R i * Phase.widths S j * mix a b (f i j) =
      (a+b)/2 * (Phase.widths R i * Phase.widths S j) +
      (a-b)/2 * (Phase.widths R i * Phase.widths S j * f i j) := by
    unfold mix
    ring
  simp only [Phase.average,e,sum_add_distrib,← mul_sum,Phase.widths_one,mul_one]
  unfold mix
  ring

theorem interpolated {R S : Frame} {k l : Fin 22}
    (hR : Interior R) (hS : Interior S)
    (hr : Phase.x R ≤ edge k) (hs : Phase.x S ≤ edge l) (a b : ℝ) :
    Phase.tensor R S (fun i j => if i.1 = j.1 then a else b) ≤
      Phase.tensor R S (fun i j => envelope k l a b i.2 j.2) := by
  rw [Phase.tensor_left R S (fun s t => if s = t then a else b),
    Phase.tensor_right R S (envelope k l a b)]
  refine le_trans (b := mix a b (Phase.x R * Phase.x S)) (le_of_eq ?_) ?_
  · simp [Phase.sideWeight,mix]
    ring
  rcases le_total a b with e|e
  · have h := lower_bound hR hS hr hs
    refine le_trans (b := mix a b (Phase.average R S (floorAt k l))) ?_ ?_
    · unfold mix
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
    rw [mixed]
    exact average_mono _ _ (fun _ _ => le_max_left ..)
  have h := (le_abs_self _).trans (Arch.Orbit.share_bound R S)
  refine le_trans (b := mix a b (Phase.average R S Arch.Orbit.share)) ?_ ?_
  · unfold mix
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
  rw [mixed]
  exact average_mono _ _ (fun _ _ => le_max_right ..)

end StormProof

end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace StormProof
open RainProof (bend toll margin)
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Finset Arch.Orbit

def mild (K : Bank.Rates) (i j : Axis) :=
  envelope i.1 j.1 (K (i.1,true,i.2.2) (j.1,true,j.2.2))
    (K (i.1,true,i.2.2) (j.1,false,j.2.2)) i.2.2 j.2.2

theorem angled (r : ℝ) (ps : List Patch) (k l : Fin 22) {R S : Frame}
    (hR : Interior R) (hS : Interior S)
    (hr : Phase.x R ≤ edge k) (hs : Phase.x S ≤ edge l) :
    Phase.tensor R S (fun i j => Bank.both r ps (k,i) (l,j)) ≤
      Phase.tensor R S (fun i j => mild (Bank.both r ps) (k,i) (l,j)) := by
  obtain ⟨a,b,u,h⟩ := Arch.Orbit.decomposed r ps k l
  have e (p : Fin 3) (q : Fin 3) (t : ℝ) :
      envelope k l (a+t) (b+t) p q = envelope k l a b p q + t := by
    rw [envelope,envelope,← max_add_add_right]
    unfold mix
    congr 1 <;> ring
  simp only [mild,h,Bool.true_eq_false,if_true,if_false,e]
  rw [Phase.tensor_add,Phase.tensor_add]
  exact add_le_add (interpolated hR hS hr hs a b) le_rfl

def sheltered (X : Table) := Interior X.1.1 ∧
  ∀ k : Fin 22, k.val < 16 → 0 < baseWeight k X → Phase.x X.1.1 ≤ edge k

def rule (K : Bank.Rates) (i j : Axis) :=
  if Storm.joined i.1 j.1 then mild K i j else averaged K i j

theorem bounded (r : ℝ) (ps : List Patch) {X Y : Table} (hx : sheltered X) (hy : sheltered Y) :
    link (Bank.both r ps) mark (X,Y) ≤ link (rule (Bank.both r ps)) mark (X,Y) := by
  rw [group,group]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  by_cases hj : Storm.joined k l = true
  · have f : k.val < 16 ∧ l.val < 16 := by
      unfold Storm.joined at hj
      have hh := of_decide_eq_true hj
      omega
    rcases (weight_nn k X).eq_or_lt with e|e
    · simp [← e]
    rcases (weight_nn l Y).eq_or_lt with d|d
    · simp [← d]
    simp only [rule,hj,if_true]
    exact mul_le_mul_of_nonneg_left (angled r ps k l hx.1 hy.1 (hx.2 k f.1 e) (hy.2 l f.2 d))
      (mul_nonneg e.le d.le)
  simp only [rule,hj]
  exact mul_le_mul_of_nonneg_left (Arch.Orbit.angular r ps k l _ _)
    (mul_nonneg (weight_nn k X) (weight_nn l Y))

end StormProof

end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace StormProof
open RainProof (bend toll margin)
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Arch.Orbit Cap.FastCheck

theorem share_in (i j : Fin 3) : Arch.Orbit.share i j ∈ Icc (-1:ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [Arch.Orbit.share]

theorem floor_in (k l : Fin 22) (i j : Fin 3) :
    floorAt k l i j ∈ Icc (-1:ℝ) 1 := by
  have h (k : Fin 22) (i : Fin 3) : w (Storm.delta k) i ∈ Icc (0:ℝ) 1 := by
    unfold w
    have hh := weight_ok (delta_ok k).1 i
    exact ⟨Rat.cast_nonneg.mpr hh.1, by exact_mod_cast hh.2⟩
  have p := (mul_le_mul (h k i).2 (h l j).2 (h l j).1 zero_le_one).trans_eq (one_mul _)
  have n := mul_nonneg (h k i).1 (h l j).1
  have e (k : Fin 22) (j : Fin 3) : bend k * j.val / 2 ∈ Icc (0:ℝ) (1/4) := by
    have a := margin k
    have x : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
    have y := mul_le_mul a.2.2.1 x (by positivity) (by norm_num)
    exact ⟨div_nonneg (mul_nonneg a.2.1 (by positivity)) (by norm_num),by linarith only [y]⟩
  have hm := le_max_left (toll k) (toll l)
  have ht := max_le (margin k).2.2.2.2.1 (margin l).2.2.2.2.1
  rw [floorAt]
  constructor
  · linarith only [n,ht,(e k j).2,(e l i).2]
  linarith only [p,hm,(margin k).2.2.2.1,(e k j).1,(e l i).1]

theorem mix_le {a b c d p : ℝ} (ha : a ≤ c) (hb : b ≤ d) (hp : p ∈ Icc (-1:ℝ) 1) :
    mix a b p ≤ mix c d p :=
  div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ha (by linarith only [hp.1]))
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp.2))) (by norm_num)

theorem rule_nn {K : Bank.Rates} (h : ∀ i j, 0 ≤ K i j) (i j : Axis) :
    0 ≤ rule K i j := by
  rw [rule]
  split
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (mix_le (h _ _) (h _ _) (share_in ..))
    simp [mix]
  exact averaged_nn h i j

theorem bound_price {K : Bank.Rates} {U W : TinyNative.Cells}
    (h : ∀ i j, K i j ≤ actual U i j) (m : ∀ i j, averaged K i j ≤ actual W i j) (i j : Axis) :
    rule K i j ≤ actual (Storm.board U W).read i j := by
  simp only [rule,Storm.board,TinyNative.Index.read,Pole.Native.get_eq,actual]
  split
  · simp only [mild,envelope,Storm.value,Storm.frac,TinyNative.Delta.Orbit.share,
      Rat.cast_max,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,
      Rat.cast_ofNat,Rat.cast_natCast]
    exact max_le_max (mix_le (h _ _) (h _ _) (floor_in ..))
      (mix_le (h _ _) (h _ _) (share_in ..))
  exact m i j

end StormProof

end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace StormProof
open Threshold
variable {ps : List Patch} {r : ℝ} {K : Bank.Rates} {A : Set Table}

theorem support_price
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, rule (Bank.both r ps) i j ≤ K i j)
    (ha : ∀ᵐ x ∂tableLaw.restrict A, sheltered x) :
    quadratic (Bank.both r ps) (masses A) ≤ quadratic K (masses A) := by
  have hk (i j) := (rule_nn hn i j).trans (hu i j)
  have e : ∀ i j, Bank.both r ps i j = Bank.both r ps j i := fun _ _ => add_comm _ _
  have h := link_kernel mark_nn mark_meas mark_int hn e
  have k := link_kernel mark_nn mark_meas mark_int hk hs
  unfold masses
  rw [← link_cross mark_int h A,← link_cross mark_int k A,row_cross h,row_cross k]
  refine integral_mono_ae (row_int h A).integrableOn (row_int k A).integrableOn ?_
  filter_upwards [ha] with x hx
  refine integral_mono_ae (h.rows x).integrableOn (k.rows x).integrableOn ?_
  filter_upwards [ha] with y hy
  exact (bounded r ps hx hy).trans (Downwind.link_mono hu x y)

open Arch.Directed

theorem crop {ps : List Patch} {r : ℝ} {Q : Scenario} {p : Arch.Directed.Pair} {A : Set Table}
    {K : Bank.Rates} (hm : Measurable Q.f)
    (hn : ∀ i j, 0 ≤ Bank.both r ps i j)
    (hs : ∀ i j, K i j = K j i)
    (hu : ∀ i j, rule (Bank.both r ps) i j ≤ K i j)
    (h : Obstruction (Bank.both r ps) (net Q p) A)
    (ha : ∀ᵐ x ∂tableLaw.restrict A, sheltered x) :
    ∃ B ⊆ A, Obstruction K (net Q p) B := by
  have hk (i j) := (rule_nn hn i j).trans (hu i j)
  obtain ⟨B,hb,hb',bad,act⟩ := trim_bad mark_nn mark_meas mark_int hk hs
    (net_meas hm p) (net_int Q p) h.meas
    (h.bad.trans_le (support_price hn hs hu ha))
  have sub := Set.preimage_mono (f := northTag) hb
  refine ⟨B,hb,hb',?_,(measureReal_mono sub).trans h.mass,bad,act⟩
  exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
    (ae_of_all _ NorthSize.weight_nn) (ae_of_all _ fun _ h => sub h)).trans h.size

end StormProof

end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace StormProof
open RainProof (bend toll margin)
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Arch.Orbit

theorem corners : ∀ k : Fin 22, k.val < 16 →
    (Native.table k).s = true ∧ Storm.bound (Native.table k).b (Native.table k).l ≤ Storm.shift k := by
  decide +kernel

theorem antitone (b : Bool) {x y : ℚ} (h : x ≤ y) : Storm.bound b y ≤ Storm.bound b x := by
  unfold Storm.bound
  split_ifs <;> norm_num <;> linarith

theorem fixed_sign {g : Base} {T : Tilt} {B : Panel} {l u : ℚ} {x : Table}
    (h : Setup g T) (hb : B.good) (hl : l < u) (hx : x ∈ regular (piece T B l u))
    (he : Storm.held (sweepAt g (directions B) l u) (directions B) = true) : sheltered x := by
  refine ⟨hx.2,?_⟩
  intro k hk hw
  have hp : 0 < Bank.hat k B.ring.C.straight B.ring.b (Hats.height x.1.1) := by
    rw [B.sector.tag_eq _ hx.1.1] at hw
    exact hw
  have hm := hp.trans_le ((billed_ok h hb (piece_sub hl hx)).2 k)
  rw [billable,Position.roof,TinyNative.Delta.crest] at hm
  split at hm
  · next a =>
    obtain ⟨e,f,_⟩ := a
    obtain ⟨i,j⟩ := Prod.mk.inj e
    obtain ⟨s,t⟩ := corners k hk
    simp only [Storm.held,i,s,Bool.not_true,Bool.false_or,decide_eq_true_eq] at he
    have hle := (antitone (directions B).b f).trans (j.symm ▸ t)
    exact ((projected h B l u).longitude (sight h hb hx.1.1)).2.trans
      (Rat.cast_le.mpr (he.trans hle))
  simp at hm

end StormProof

end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace StormProof
open RainProof (bend toll margin)
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Floe

theorem fixed_tile {g : Base} {T : Tilt} {y : Plot} {q : ℚ} {x : Table}
    (h : Setup g T) (d : Dilation g T q) (hb : y.b.good) (h₀ : 0 ≤ y.l) (hl : y.l < y.u)
    (hx : x ∈ piece T y.b (Floe.factor q (directions y.b)*y.l) (Floe.factor q (directions y.b)*y.u))
    (hR : Interior x.1.1)
    (he : Storm.fixed (Fjord.tile (Fjord.stretch g) g (parcel y)) = true) :
    sheltered x := by
  by_cases hn : (directions y.b).north = true
  · simp only [Floe.factor,if_pos hn,one_mul] at hx
    simp only [Fjord.tile,parcel,hn,↓reduceIte,Sky.tile,Storm.fixed] at he
    exact StormProof.fixed_sign h hb hl ⟨hx,hR⟩ he
  simp only [Floe.factor,if_neg hn] at hx
  have hx' := larger d h₀ hl (piece_sub (mul_lt_mul_of_pos_left hl d.pos) ⟨hx,hR⟩)
  have hl' := top_gt d h₀ hl
  have hy : (y.l:ℝ) < (y.b.strip T).y x.1.1 := by
    have ht := hx'.2.1
    change 0 < ((y.b.strip T).y x.1.1-y.l)/(↑(Fjord.stretch g*y.u)-y.l) at ht
    have hg := (lt_div_iff₀ (sub_pos.mpr (Rat.cast_lt.mpr hl'))).mp ht
    rw [zero_mul] at hg
    exact sub_pos.mp hg
  refine StormProof.fixed_sign h hb hl' ⟨piece_mem hx'.1.1 hy,hR⟩ ?_
  simp only [Fjord.tile,parcel,hn,Bool.false_eq_true,↓reduceIte,Storm.fixed,sweepAt] at he ⊢
  exact he


def guard (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (v : Values) (y : Parcel) :=
  Storm.fixed (Fjord.tile (Fjord.stretch g) g y) || (sift (Floe.retainAt D r g p y) v).isEmpty

end StormProof

end Arch

namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace StormProof
open RainProof (bend toll margin)
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Floe Arch.Directed

theorem windward {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {p p' : Arch.Directed.Pair} {q : ℚ} {P : Route} {A : Set Table} {v : Values}
    (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true) (hp : p.check = true)
    (hv : checkBlocks (Floe.retained Native.table r g p (corridors P)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ Floe.omitted Q.T g q P)
    (hg : ((corridors P).flatMap Corridor.parcels).all (StormProof.guard Native.table r g p v) = true)
    (ha : ∀ x ∈ A, net Q p' x ≤ bill mark (vector v) x) :
    ∀ᵐ x ∂tableLaw.restrict A, sheltered x := by
  rw [Floe.retained,corridors_eq,List.flatMap_map] at hv
  rw [corridors_eq] at hg
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (Floe.plots_cover Q.T d.one ok),ae_restrict_of_ae Mesh.almost] with x hx hP hR
  obtain ⟨y,hy,hx'⟩ := hP
  obtain ⟨hb,hl,hu⟩ := plots_ok ok hy
  have test := List.all_eq_true.mp hg (parcel y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
  rw [StormProof.guard,Bool.or_eq_true] at test
  rcases test with lt|eq
  · exact StormProof.fixed_tile (y := y) h d hb hl hu hx' hR lt
  have g' := Floe.active_cover (y := y) h d hd k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))
  have a := split_point (Q := Q) (g := g) (q := q) (y := y) hx' (fun h => sub x hx ⟨y,hy,h⟩)
  have gt := g'.trimmed v
  have e : sift (Floe.retainAt Native.table r g p (parcel y)) v = [] :=
    List.isEmpty_iff.mp eq
  rw [e] at gt
  cases gt with
  | nil h => exact (h ⟨⟨a,hR⟩,ha x hx⟩).elim

end StormProof

end Arch

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

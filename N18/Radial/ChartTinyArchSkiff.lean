import N18.Radial.ChartTinyArchDock
import N18.Radial.ChartTinyDeltaScout

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Tide
open Quick Fleet
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

namespace Skiff
open Ribbon (Fan)
open First.Inland.Arch (window)
open Latitude.Dawn (Done)
def fast (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :=
  let d := x.desk
  let cache := Rise.board fan d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Dock.matched x f cache L R).funded (contract U a)
  let layers := Loft.layers bundle d p cache
  let rs := Spray.view v.start layers
  let bs := Cloud.stock rs
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  let zs := (Scout.scout d j bs 13 10000).stock
  let zz := (Scout.scout c v.turns zs 13 20000).stock
  let es := (Scout.scout u v.finish zz 13 150000).stock
  let ys := Sail.trim (Upfront.late (contract U a)) (es.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    c.allowed && u.allowed && every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) &&
    p.check && bs.all Clip.ok && Cloud.tested d rs zs &&
    Cloud.tested c (Spray.view v.stop layers) zz &&
    checkBlocks ys && qs.any (GustCheck.single U U d.t a ys n)

theorem motion (fan : Fan) (bundle : PairedRates.Bundle) (v : SprayCheck.Plan) (f : Range)
    (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values) (j n : ℕ) (qs : List Prism.Profile) :
    ∃ (ν : SprayCheck.Plan) (i : ℕ), fast fan bundle v f x L R a j n qs = Dock.fast fan bundle ν f x L R a i n qs := by
  let d := x.desk
  let cache := Rise.board fan d
  let V := (Spray.aim x v.start).read
  let U := (Spray.aim x v.stop).read
  let p := (Dock.matched x f cache L R).funded (contract U a)
  let layers := Loft.layers bundle d p cache
  let rs := Spray.view v.start layers
  let bs := Cloud.stock rs
  let c := {d with kernel := V}
  let u := {d with kernel := U}
  obtain ⟨i,hi⟩ := Scout.peel_eq d j bs 13 10000
  obtain ⟨k,hk⟩ := Scout.peel_eq c v.turns (Spray.peel d i bs) 13 20000
  obtain ⟨l,hl⟩ := Scout.peel_eq u v.finish (Spray.peel c k (Spray.peel d i bs)) 13 150000
  refine ⟨⟨v.start,v.stop,k,l⟩,i,?_⟩
  rw [fast,Dock.fast]
  dsimp only
  rw [hi,hk,hl]

variable (fan : Fan) (C : Belt) (ν : SprayCheck.Plan) (credit : Values) (qs : List Prism.Profile)

def scan (b : ℚ) (x : Ready) (bundle : PairedRates.Bundle) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && fast fan bundle ν (C.slab a s.stop) y x.left x.right credit s.steps s.turns qs) &&
      scan b x bundle s.stop ss

def solves (a b : ℚ) (ss : List RunRow) :=
  let x := prepare C
  scan fan C ν credit qs b x (PairedRates.prepare x.x.desk.rates) a ss

theorem found_row {a b : ℚ} {ss : List RunRow} (h : solves fan C ν credit qs a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ (t : ℚ) (s : RunRow) (v : SprayCheck.Plan) (i : ℕ), found fan (C.slab t s.stop) v credit qs s.path i s.turns = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    rw [solves, scan] at h
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    rw [solves, scan] at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · obtain ⟨ok,hf⟩ := (Bool.and_eq_true ..).mp v
      let y := (prepare C).x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
      obtain ⟨w,i,h⟩ := motion fan (PairedRates.prepare (prepare C).x.desk.rates) ν (C.slab a s.stop)
        y (prepare C).left (prepare C).right credit s.steps s.turns qs
      rw [h,Dock.fast_eq] at hf
      refine ⟨a,s,w,i,?_,hx.1.le,e⟩
      rw [found,Bool.and_eq_true]
      refine ⟨ok,?_⟩
      unfold y at hf
      rw [prepare_eq] at hf
      exact hf
    exact ih g ⟨e,hx.2⟩

def verify (i j a b : ℕ) (ss : List RunRow) :=
  decide (b ≤ 990000 ∧ j ≤ 60000) &&
    solves fan (window i j false) ν credit qs (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {ss : List RunRow}
    (h : verify fan ν credit qs i j a b ss = true) : Done a b i j := by
  intro p t E hp hq ht hi hc he
  obtain ⟨v,test⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨u,w⟩ : b ≤ 990000 ∧ j ≤ 60000 := of_decide_eq_true v
  have tr : t < rad b := hi.2.resolve_right (show b ≠ 1000000 by omega)
  have tl : rad a ≤ t := hi.1.1
  have hD : depth t ∈ Ioc ((1000000-(b:ℚ):ℚ):ℝ) ((1000000-(a:ℚ):ℚ):ℝ) := by
    push_cast
    unfold rad at tl tr
    unfold depth
    constructor <;> linarith only [tl,tr]
  obtain ⟨l,s,_,_,pass,hx⟩ := found_row fan _ ν credit qs test hD
  refine paid hp hq ht pass ?_ ?_ ?_ ?_ ?_ he
  · change 0 ≤ (i:ℚ)/1000000
    positivity
  · change (j:ℚ)/1000000 ≤ 3/50
    have e : (j:ℚ) ≤ 60000 := by exact_mod_cast w
    linarith only [e]
  · simpa only [Belt.slab,window,rad,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using hc
  · simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    unfold depth at hx
    constructor <;> linarith only [hx.1,hx.2]
  · change false = true ↔ 99/100 ≤ t
    have k : (b:ℝ) ≤ 990000 := by exact_mod_cast u
    unfold rad at tr
    exact ⟨by simp,fun q => by linarith only [k,tr,q]⟩

end Skiff
end Tide

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

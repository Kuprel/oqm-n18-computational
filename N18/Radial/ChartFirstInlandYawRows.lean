import N18.Radial.ChartFirstInlandYawPaid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Yaw
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Tack (Choice)
open Crosswind (prototype)
variable (credit : Values) (qs : List Choice) (C : Belt)

def scan (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && check y L R credit s.steps s.turns qs) &&
      scan b x L R s.stop ss

def batch (a b : ℚ) (ss : List RunRow) :=
  scan credit qs C b (prototype C) (OrbitPair.edge C.l) (OrbitPair.edge C.u) a ss

theorem found {a b : ℚ} {ss : List RunRow} (h : batch credit qs C a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t, ∃ s : RunRow, quick credit qs (C.slab t s.stop) s.path s.steps s.turns = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    rw [batch, scan] at h
    change (quick credit qs (C.slab a s.stop) s.path s.steps s.turns && batch credit qs C s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

open Latitude.Dawn (Done)

def full (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    batch credit qs (window i j polar) (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem fullLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : full credit qs i j a b polar ss = true) : Done a b i j := by
  intro p t E hp hq ht hi hc he
  obtain ⟨v,test⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨u,_,g⟩ := of_decide_eq_true v
  by_cases top : t = 1
  · subst t
    exact Tiny.Pole.inner_paid hp hq he
  have tr : t < rad b := by
    rcases hi.2 with h|eq
    · exact h
    subst b
    simpa [rad] using lt_of_le_of_ne ht.2 (by assumption)
  have tl : rad a ≤ t := hi.1.1
  have hD : depth t ∈ Ioc ((1000000-(b:ℚ):ℚ):ℝ) ((1000000-(a:ℚ):ℚ):ℝ) := by
    push_cast
    unfold rad at tl tr
    unfold depth
    constructor <;> linarith only [tl,tr]
  obtain ⟨l,s,pass,hx⟩ := found credit qs _ test hD
  refine paid credit qs hp hq ht pass ?_ ?_ ?_ ?_ ?_ he
  · change (0:ℚ) ≤ i/1000000
    positivity
  · change (j:ℚ)/1000000 ≤ 3/50
    have u' : (j:ℚ) ≤ 60000 := by exact_mod_cast u
    linarith only [u']
  · simpa only [Belt.slab,window,rad,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using hc
  · simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    unfold depth at hx
    constructor <;> linarith only [hx.1,hx.2]
  · change polar = true ↔ 99/100 ≤ t
    unfold rad at tl tr
    split at g
    · next e =>
      have k : (990000:ℝ) ≤ a := by exact_mod_cast g
      exact ⟨fun _ => by linarith only [k,tl],fun _ => e⟩
    · next e =>
      have k : (b:ℝ) ≤ 990000 := by exact_mod_cast g
      exact ⟨fun eq => (e eq).elim,fun q => by linarith only [k,tr,q]⟩



def fast (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  let r := Crosswind.cache C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    scan credit qs C (1000000-(a:ℚ)) r.1 r.2.low.read r.2.high.read (1000000-(b:ℚ)) ss

theorem fastLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : fast credit qs i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  simp only [fast,Crosswind.cache_fst,Crosswind.cache_low,Crosswind.cache_high] at h
  exact fullLift credit qs (polar:=polar) (ss:=ss) h

end Chart.First.Inland.Yaw
end
end N18.Interpolation.LabelLaw.Ball

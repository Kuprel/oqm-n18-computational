import N18.Radial.ChartFirstInlandTwinRows
import N18.Radial.ChartTinyArchFjordRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Ferry
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (κ : ℚ) (credit : Values) (qs : List Prism.Profile)

def check (x : TinyNative.Delta.Directed.Wind) (n m : ℕ) :=
  Fjord.check κ x credit n m qs

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {κ : ℚ} {credit : Values} {qs : List Prism.Profile}
    {v : Tiny.Arch.Range} {P : Route} {n m : ℕ}
    (h : (usable P && check κ credit qs (Crosswind.wind v P) n m) = true)
    (_c₀ : 0 ≤ v.c₁) (_c₁ : v.c₂ ≤ 3/50)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Tiny.Arch.Orbit.averaged (Bank.both (interpolation p) highPairs) i j ≤
      actual (OrbitStep.kernel v) i j := Tiny.Arch.Orbit.bound_ok highPairs hr
  have hn := Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1
  obtain ⟨q,b,h⟩ := Tiny.Arch.FjordCheck.check_sound h
  rw [Crosswind.wind_eq] at h
  have hf := Tiny.Arch.Floe.fjord_ok (Q := Q) (v.setup hc hb)
    (Inland.Arch.prepared v hp hq ht hi) ok hn ((demand_covariant hp hq).meas _)
    (Tiny.Arch.Directed.bound_ok highPairs hr) (Tiny.Cap.FastCheck.bound_ok highPairs hr) upper h
  exact Tiny.by_trim_inner hp hq ht (fun _ _ => add_comm _ _) (fun _ _ => le_rfl) hf he

variable (C : Belt)

def scan (b : ℚ) (x : TinyNative.Delta.Directed.Wind) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && check κ credit qs y s.steps s.turns) && scan b x s.stop ss

def batch (a b : ℚ) (ss : List RunRow) :=
  scan κ credit qs C b (Crosswind.cache C).1 a ss

theorem found {a b : ℚ} {ss : List RunRow} (h : batch κ credit qs C a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t, ∃ s : RunRow, (usable s.path && check κ credit qs
      (Crosswind.wind (C.slab t s.stop) s.path) s.steps s.turns) = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  simp only [batch,Crosswind.cache_fst] at h
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    rw [scan] at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih ⟨e,hx.2⟩ g

open Latitude.Dawn (Done)

def full (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    batch κ credit qs (window i j polar) (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem fullLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : full κ credit qs i j a b polar ss = true) : Done a b i j := by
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
  obtain ⟨l,s,pass,hx⟩ := found κ credit qs _ test hD
  refine paid hp hq ht pass ?_ ?_ ?_ ?_ ?_ he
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

end Chart.First.Inland.Ferry
end
end N18.Interpolation.LabelLaw.Ball

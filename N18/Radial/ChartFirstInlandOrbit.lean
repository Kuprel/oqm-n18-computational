import N18.Radial.ChartFirstInlandPropel
import N18.Radial.ChartTinyArchOrbitBoard
import N18.Radial.ChartTinyDeltaSpin

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.OrbitStep
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta


open Tiny.Cap.FastCheck
open Inland.Arch (window)
open N18.Radial.TinyNative.Delta.Quick

def kernel (v : Tiny.Arch.Range) :=
  Tiny.Arch.Orbit.kernelAt highPairs (v.c₁/(3/50)) (v.c₂/(3/50))

def desk (v : Tiny.Arch.Range) (P : Route) :=
  TinyNative.Delta.Orbit.assemble Native.table (lowPairs.map (Pole.Native.entry true))
    (highPairs.map (Pole.Native.entry false)) (v.c₁/(3/50)) (v.c₂/(3/50))
    Pole.tariff Wing.capacity v.baseFrame (Inland.Arch.books v) (corridors P)

theorem desk_eq (v : Tiny.Arch.Range) (P : Route) :
    desk v P = boardDesk (kernel v) v.baseFrame (Inland.Arch.books v) P := by
  simp only [desk,TinyNative.Delta.Orbit.assemble,Native.stash_eq,boardDesk,kernel,
    Tiny.Arch.Orbit.kernelAt]

def quick (v : Tiny.Arch.Range) (P : Route) (n m : ℕ) (z : Values) :=
  let x := desk v P
  usable P && Propel.test x x.kernel x.kernel n m z

set_option maxHeartbeats 1400000

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Tiny.Arch.Range} {P : Route} {n m : ℕ} {z : Values}
    (h : quick v P n m z = true) (_c₀ : 0 ≤ v.c₁) (_c₁ : v.c₂ ≤ 3/50)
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
      actual (kernel v) i j := Tiny.Arch.Orbit.bound_ok highPairs hr
  have hn := Tiny.Arch.Orbit.averaged_nn
    (Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1)
  rw [desk_eq] at h
  obtain ⟨hs,hf⟩ := Propel.verify (Q := Q) (v.setup hc hb)
    (Inland.Arch.prepared v hp hq ht hi) ok (fun i j => (hn i j).trans (upper i j))
    ((demand_covariant hp hq).meas _) (Or.inl rfl) (fun _ _ => le_rfl) h
  exact Tiny.Arch.Orbit.by_trim_inner hp hq ht hs upper hf he

variable (C : Belt)

def prototype := desk (C.slab 0 0) (fun _ => [])

def batch (a b : ℚ) (ss : List RunRow) :=
  let x := prototype C
  Propel.checks C b x x.kernel x.kernel a ss

theorem found {a b : ℚ} {ss : List RunRow} (h : batch C a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t, ∃ s : RunRow, quick (C.slab t s.stop) s.path s.steps s.turns s.warm = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change (quick (C.slab a s.stop) s.path s.steps s.turns s.warm && batch C s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

open Latitude.Dawn (Done)

def full (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    batch (window i j polar) (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem fullLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : full i j a b polar ss = true) : Done a b i j := by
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
  obtain ⟨l,s,pass,hx⟩ := found _ test hD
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

theorem valid {x y : Desk} {n m : ℕ} {z : Values}
    (e : y.nodes = Native.table)
    (h : Propel.cover x y y n m z = true) :
    ∃ w, Propel.test x y.kernel y.kernel n 0 w = true := by
  simp only [Propel.cover,Fees.chargeFor_eq,Outline.stockFor_eq,
    Incremental.retainedClips_eq] at h
  obtain ⟨a,d⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨w,b⟩ := Propel.witness d
  refine ⟨w,?_⟩
  rw [Propel.test]
  simp only [Propel.bid,Desk.allowed,e] at b
  exact (Bool.and_eq_true ..).mpr ⟨a,b⟩

theorem certified {a b : ℚ} {x : Desk} {ss : List RunRow}
    (e : x.nodes = Native.table)
    (h : Propel.run C b x x x a ss = true) :
    ∃ ts, Propel.checks C b x x.kernel x.kernel a ts = true := by
  induction ss generalizing a with
  | nil => exact ⟨[],h⟩
  | cons s ss ih =>
    simp only [Propel.run,Bool.and_eq_true] at h
    obtain ⟨⟨u,v⟩,g⟩ := h
    obtain ⟨w,k⟩ := valid e v
    obtain ⟨ts,p⟩ := ih g
    refine ⟨{ s with warm := w, turns := 0 } :: ts,?_⟩
    simp only [Propel.checks,Bool.and_eq_true]
    exact ⟨⟨u,k⟩,p⟩

def assess (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  let x := prototype C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    Propel.run C (1000000-(a:ℚ)) x x x (1000000-(b:ℚ)) ss

theorem assessLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : assess i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  obtain ⟨p,q⟩ := (Bool.and_eq_true ..).mp h
  have e : (prototype (window i j polar)).nodes = Native.table := by
    rw [prototype,desk_eq]
    rfl
  obtain ⟨ts,v⟩ := certified _ e q
  apply fullLift (ss := ts) (polar := polar)
  exact (Bool.and_eq_true ..).mpr ⟨p,v⟩

end Chart.First.Inland.OrbitStep
end
end N18.Interpolation.LabelLaw.Ball

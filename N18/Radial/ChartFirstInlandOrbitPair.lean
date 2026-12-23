import N18.Radial.ChartFirstInlandOrbit
import N18.Radial.ChartFirstInlandTrio

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.OrbitPair
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta


open Tiny.Cap.FastCheck
open Inland.Arch (window)
open N18.Radial.TinyNative.Delta.Quick

def edge (u : ℚ) := Tiny.Arch.Orbit.kernelAt highPairs (u / (3/50)) (u / (3/50))

def quick (v : Tiny.Arch.Range) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && Propel.test (OrbitStep.desk v P) (edge v.c₁) (edge v.c₂) n m z

set_option maxHeartbeats 1600000

theorem paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Tiny.Arch.Range} {P : Route} {n m : ℕ} {z : Values}
    (h : quick v P n m z = true) (c₀ : 0 ≤ v.c₁) (c₁ : v.c₂ ≤ 3/50)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have hi₀ : ((v.c₁/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Rat.cast_nonneg.mpr (div_nonneg c₀ (by norm_num)),?_⟩
    exact hr.1.trans (parameter_bounds hp hq).2
  have hi₁ : ((v.c₂/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨(parameter_bounds hp hq).1.trans hr.2,?_⟩
    exact_mod_cast (div_le_one (show (0:ℚ) < 3/50 by norm_num)).mpr c₁
  rw [OrbitStep.desk_eq] at h
  have single (c : ℚ) (e : c = v.c₁ ∨ c = v.c₂)
      (hc' : ((c/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1) :
      meets ((c/(3/50):ℚ):ℝ) highPairs (required hp hq (tilt t ht)) E := by
    have upper : ∀ i j, Tiny.Arch.Orbit.averaged (Bank.both ((c/(3/50):ℚ):ℝ) highPairs) i j ≤ actual (edge c) i j :=
      Tiny.Arch.Orbit.bound_ok highPairs ⟨le_rfl,le_rfl⟩
    have hn := Tiny.Arch.Orbit.averaged_nn (Bank.both_nn hc' ((Bool.and_eq_true _ _).mp high_check).1)
    have leK : ∀ i j, actual (edge c) i j ≤ actual (OrbitStep.kernel v) i j := by
      intro i j
      rw [edge,OrbitStep.kernel,← Tiny.Arch.Orbit.edge,← Tiny.Arch.Orbit.edge,max_self]
      rcases e with h|h
      · rw [h]
        exact le_max_left _ _
      · rw [h]
        exact le_max_right _ _
    obtain ⟨hs,hf⟩ := Propel.verify (Q := Q) (v.setup hc hb) (Inland.Arch.prepared v hp hq ht hi) ok
      (fun i j => (hn i j).trans (upper i j)) ((demand_covariant hp hq).meas _)
      (e.imp (congrArg edge) (congrArg edge)) leK h
    exact Tiny.Arch.Orbit.by_trim known_high hc' ((Bool.and_eq_true _ _).mp high_check).1 hs upper
      ((demand_covariant hp hq).meas _) (demand_integrable hp hq _) hf he
  exact paid_of_meets he.1 (Endpoint.between hr (single _ (Or.inl rfl) hi₀) (single _ (Or.inr rfl) hi₁))

variable (C : Belt)

def batch (a b : ℚ) (ss : List RunRow) :=
  Propel.checks C b (OrbitStep.prototype C) (edge C.l) (edge C.u) a ss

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


def block (u : ℚ) := OrbitStep.prototype ⟨u,u,true⟩

theorem block_eq (u : ℚ) : (block u).kernel = edge u := by
  rw [block,OrbitStep.prototype,OrbitStep.desk_eq]
  rfl

theorem node_eq (u : ℚ) : (block u).nodes = Native.table := by
  rw [block,OrbitStep.prototype,OrbitStep.desk_eq]
  rfl

theorem valid {x : Desk} {l u : ℚ} {n m : ℕ} {z : Values}
    (h : Propel.cover x (block l) (block u) n m z = true) :
    ∃ w, Propel.test x (edge l) (edge u) n 0 w = true := by
  simp only [Propel.cover,Fees.chargeFor_eq,Outline.stockFor_eq,Incremental.retainedClips_eq] at h
  obtain ⟨a,d⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨w,e⟩ := Propel.witness d
  refine ⟨w,?_⟩
  rw [Propel.test]
  simp only [Propel.bid,Desk.allowed,node_eq,block_eq] at e
  exact (Bool.and_eq_true ..).mpr ⟨a,e⟩

theorem certified {a b : ℚ} {x : Desk} {ss : List RunRow}
    (h : Propel.run C b x (block C.l) (block C.u) a ss = true) :
    ∃ ts, Propel.checks C b x (edge C.l) (edge C.u) a ts = true := by
  induction ss generalizing a with
  | nil => exact ⟨[],h⟩
  | cons s ss ih =>
    simp only [Propel.run,Bool.and_eq_true] at h
    obtain ⟨⟨u,v⟩,g⟩ := h
    obtain ⟨w,e⟩ := valid v
    obtain ⟨ts,p⟩ := ih g
    refine ⟨{ s with warm := w, turns := 0 } :: ts,?_⟩
    simp only [Propel.checks,Bool.and_eq_true]
    exact ⟨⟨u,e⟩,p⟩

def decideRows (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    Propel.run C (1000000-(a:ℚ)) (OrbitStep.prototype C) (block C.l) (block C.u) (1000000-(b:ℚ)) ss

theorem decideRowsLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : decideRows i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  obtain ⟨p,q⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨ts,v⟩ := certified _ q
  apply fullLift (ss := ts) (polar := polar)
  exact (Bool.and_eq_true ..).mpr ⟨p,v⟩

/-- Form both endpoint boards and the joint board with shared patch matrices. -/
def split (C : Belt) :=
  let d := TinyNative.stash (TinyNative.stash Native.table).val
  let base := lowPairs.map (Pole.Native.entry true)
  let top := highPairs.map (Pole.Native.entry false)
  let m := TinyNative.matrixCache (base.map (TinyNative.Entry.patch d.val))
  let n := TinyNative.matrixCache (top.map (TinyNative.Entry.patch d.val))
  let l := C.l / (3/50)
  let u := C.u / (3/50)
  Paired.Bounds.mk (TinyNative.Delta.Orbit.clip m.read n.read l u)
    (TinyNative.Delta.Orbit.clip m.read n.read l l)
    (TinyNative.Delta.Orbit.clip m.read n.read u u)

def fast (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  let r := split C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    Propel.run C (1000000-(a:ℚ)) (Propel.install C r.full)
      (Propel.install ⟨C.l,C.l,true⟩ r.low)
      (Propel.install ⟨C.u,C.u,true⟩ r.high) (1000000-(b:ℚ)) ss

theorem fastLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : fast i j a b polar ss = true) : Latitude.Dawn.Done a b i j :=
  decideRowsLift (polar := polar) (ss := ss) h

end Chart.First.Inland.OrbitPair
end
end N18.Interpolation.LabelLaw.Ball

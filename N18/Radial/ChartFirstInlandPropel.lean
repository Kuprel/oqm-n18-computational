import N18.Radial.ChartFirstInlandFees

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Propel
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta

open Tiny.Arch.Fleet TinyNative.Delta.Quick
open Tiny.Cap.FastCheck (actual)

open Endpoint (enlarge shared between endpoint_le edge block node_eq block_eq)

/-- This iteration only proposes a positive certificate. Each endpoint is
tested against the original, rational entries of its kernel. -/
def spin (U : Cells) (w r : Values) : Values :=
  let L := powerTable U w r
  let p := iterate66 L 40 (create fun _ => fixed)
  create fun i => toQ (Int.ofNat (N18.Radial.TinyNative.Delta.entry p i))

def pin (U : Cells) (w r : Values) :=
  TinyNative.Cap.allowed Native.table U && schurTest U w (spin U w r) r

def pair (L R : Cells) (w : Values) (bs : List TinyNative.Delta.Block) :=
  let r := charges bs w
  pin L w r && pin R w r

def test (x : Desk) (L R : Cells) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := chargeFor x ts
  let bs := stockFor x p ts
  let ys := (retainedClips x n bs).map Clip.decode
  let w := refineWeights x.kernel ys m z
  x.allowed && checkCharge p && bs.all Clip.ok && pair L R w ys

set_option maxHeartbeats 1600000

theorem verify {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {P : Route}
    {U V L R : Cells} {n m : ℕ} {z : Values}
    (h : Setup g Q.T) (k : Prepared r Q) (ok : usable P = true)
    (hn : ∀ i j, 0 ≤ actual V i j) (hm : Measurable Q.f)
    (hv : V = L ∨ V = R) (leK : ∀ i j, actual V i j ≤ actual U i j)
    (hc : test (boardDesk U g r P) L R n m z = true) :
    (∀ i j, actual V i j = actual V j i) ∧
    ∀ A, Obstruction (actual V) Q.f A → False := by
  let p := paidOut U g P
  let bs := retained Native.table r g p (corridors P)
  let xs := bs.map Quick.pack
  let ys := (Quick.runPeel Pole.tariff U n (seed Wing.capacity) xs).map Clip.decode
  let w := refineWeights U ys m z
  rw [test,precompute_eq] at hc
  change (TinyNative.Cap.allowed Native.table U && checkCharge p &&
    xs.all Clip.ok && pair L R w ys) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := hc
  obtain ⟨ms,mu,_⟩ := Cap.FastCheck.allowed_ok a
  have hx : pin V w (charges ys w) = true := by
    obtain ⟨l,r⟩ := (Bool.and_eq_true ..).mp e
    rcases hv with rfl|rfl
    · exact l
    · exact r
  obtain ⟨allow,g'⟩ := (Bool.and_eq_true ..).mp hx
  obtain ⟨hs,hu,hb⟩ := Cap.FastCheck.allowed_ok allow
  obtain ⟨hp,ha⟩ := charge_ok b
  obtain ⟨vv,vx,he⟩ := packed c
  have hf : Tiny.Pole.Fits U (actual U) := fun _ _ => rfl
  have vf : Tiny.Pole.Fits V (actual V) := fun _ _ => rfl
  have mn (i j : Axis) := (hn i j).trans (leK i j)
  refine ⟨hs,?_⟩
  intro A hA
  have h' := shared h ok mu hs hn hb hf ms mn leK hA
  have h'' := enlarge leK h'
  have cov : Covered (due Q p) (A \ omitted Q.T g P) (xs.map Clip.decode) := by
    unfold xs
    rw [he]
    exact retained_covered h k ok hp ha vv hA.meas
  have pass : TinyNative.Delta.complete V w (spin V w (charges ys w)) ys = true := g'
  exact (sparse cov vx h'' mu ms hf (seed_ok h'') n).final pass h' hu hn hs vf
    (due_meas hm _) (due_int ..)

open Tiny.Cap.FastCheck

def quick (v : Tiny.Arch.Range) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && test (Inland.Arch.desk v P) (edge v.c₁) (edge v.c₂) n m z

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
  rw [Inland.Arch.desk_eq] at h
  have single (c : ℚ) (e : c = v.c₁ ∨ c = v.c₂)
      (hc' : ((c/(3/50):ℚ):ℝ) ∈ Icc (0:ℝ) 1) :
      meets ((c/(3/50):ℚ):ℝ) highPairs (required hp hq (tilt t ht)) E := by
    have upper : ∀ i j, Bank.both ((c/(3/50):ℚ):ℝ) highPairs i j ≤ actual (edge c) i j :=
      bound_ok highPairs ⟨le_rfl,le_rfl⟩
    have hn := Bank.both_nn hc' ((Bool.and_eq_true _ _).mp high_check).1
    have leK : ∀ i j, actual (edge c) i j ≤ actual (Inland.Arch.kernel v) i j :=
      endpoint_le highPairs (e.imp (fun h => by rw [h]) (fun h => by rw [h]))
    obtain ⟨hs,hf⟩ := verify (Q := Q) (v.setup hc hb) (Inland.Arch.prepared v hp hq ht hi) ok
      (fun i j => (hn i j).trans (upper i j)) ((demand_covariant hp hq).meas _)
      (e.imp (congrArg edge) (congrArg edge)) leK h
    exact by_trim known_high hc' ((Bool.and_eq_true _ _).mp high_check).1 hs upper
      ((demand_covariant hp hq).meas _) (demand_integrable hp hq _) hf he
  exact paid_of_meets he.1 (between hr (single _ (Or.inl rfl) hi₀) (single _ (Or.inr rfl) hi₁))

open Inland.Arch (window prototype)
variable (C : Belt)

def checks (b : ℚ) (x : Desk) (L R : Cells) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && test y L R s.steps s.turns s.warm) && checks b x L R s.stop ss

def batch (a b : ℚ) (ss : List RunRow) :=
  checks C b (prototype C) (edge C.l) (edge C.u) a ss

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

def bid (L R : Desk) (w r : Values) :=
  (L.allowed && schurTest L.kernel w (spin L.kernel w r) r) &&
    (R.allowed && schurTest R.kernel w (spin R.kernel w r) r)

/-- The search may stop as soon as the exact charges pass both endpoint tests. -/
def tryWeights (U : Cells) (L R : Desk) (ys : List TinyNative.Delta.Block) :
    ℕ → Values → Bool
  | 0,w => bid L R w (Ticks.charges ys w)
  | k+1,w =>
    let r := Ticks.charges ys w
    bid L R w r || tryWeights U L R ys k (nextWeights U w r)

theorem witness {U : Cells} {L R : Desk} {ys : List TinyNative.Delta.Block}
    {n : ℕ} {z : Values} (h : tryWeights U L R ys n z = true) :
    ∃ w, bid L R w (charges ys w) = true := by
  induction n generalizing z with
  | zero => exact ⟨z,by simpa only [tryWeights,Ticks.charges_eq] using h⟩
  | succ n ih =>
    rw [tryWeights,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨z,by simpa only [Ticks.charges_eq] using h⟩
    exact ih h

def cover (x L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := Fees.chargeFor x ts
  let bs := Outline.stockFor x p ts
  let ys := (Incremental.retainedClips x n bs).map Clip.decode
  x.allowed && checkCharge p && bs.all Clip.ok && tryWeights x.kernel L R ys m z

theorem valid {x : Desk} {l u : ℚ} {n m : ℕ} {z : Values}
    (h : cover x (block l) (block u) n m z = true) :
    ∃ w, test x (edge l) (edge u) n 0 w = true := by
  simp only [cover,Fees.chargeFor_eq,Outline.stockFor_eq,Incremental.retainedClips_eq] at h
  obtain ⟨a,d⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨w,e⟩ := witness d
  refine ⟨w,?_⟩
  rw [test]
  simp only [bid,Desk.allowed,node_eq,block_eq] at e
  exact (Bool.and_eq_true ..).mpr ⟨a,e⟩

def run (b : ℚ) (x L R : Desk) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
    (usable s.path && cover y L R s.steps s.turns s.warm) && run b x L R s.stop ss

theorem certified {a b : ℚ} {x : Desk} {ss : List RunRow}
    (h : run C b x (block C.l) (block C.u) a ss = true) :
    ∃ ts, checks C b x (edge C.l) (edge C.u) a ts = true := by
  induction ss generalizing a with
  | nil => exact ⟨[],h⟩
  | cons s ss ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨⟨u,v⟩,g⟩ := h
    obtain ⟨w,e⟩ := valid v
    obtain ⟨ts,p⟩ := ih g
    refine ⟨{ s with warm := w, turns := 0 } :: ts,?_⟩
    simp only [checks,Bool.and_eq_true]
    exact ⟨⟨u,e⟩,p⟩

def decideRows (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  let C := window i j polar
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    run C (1000000-(a:ℚ)) (prototype C) (block C.l) (block C.u) (1000000-(b:ℚ)) ss

theorem decideRowsLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : decideRows i j a b polar ss = true) : Latitude.Dawn.Done a b i j := by
  obtain ⟨p,q⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨ts,v⟩ := certified _ q
  exact fullLift (ss := ts) (polar := polar) ((Bool.and_eq_true ..).mpr ⟨p,v⟩)

end Chart.First.Inland.Propel
end
end N18.Interpolation.LabelLaw.Ball

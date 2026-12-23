import N18.Radial.ChartLatitudeDawnTop
import N18.Radial.ChartTinyArchFastRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Arch
open Tiny Tiny.Arch
open Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Pole N18.Radial.TinyNative.Delta

open Cap.FastCheck

def sail (v : Tiny.Arch.Range) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && Quick.speeding (desk v P) n m z


theorem sail_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Tiny.Arch.Range} {P : Route} {n m : ℕ} {z : Values} (h : sail v P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Offers.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((v.c₁/(3/50):ℚ):ℝ) ((v.c₂/(3/50):ℚ):ℝ) := by
    unfold bias at hc
    rw [interpolation]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have upper : ∀ i j, Bank.both (interpolation p) highPairs i j ≤ actual (kernel v) i j :=
    bound_ok highPairs hr
  have hn := Bank.both_nn (parameter_bounds hp hq) ((Bool.and_eq_true _ _).mp high_check).1
  rw [desk_eq] at h
  obtain ⟨hs,hf⟩ := Fleet.speed_verify (Q := Q) (v.setup hc hb) (prepared v hp hq ht hi) ok
    (fun i j => (hn i j).trans (upper i j)) ((demand_covariant hp hq).meas _) h
  exact by_trim_inner hp hq ht hs upper hf he

variable (C : Belt)




def batch (a b : ℚ) (ss : List RunRow) := C.fastChecks b (prototype C) a ss

theorem found {a b : ℚ} {ss : List RunRow} (h : batch C a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t, ∃ s : RunRow, sail (C.slab t s.stop) s.path s.steps s.turns s.warm = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change (sail (C.slab a s.stop) s.path s.steps s.turns s.warm && batch C s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

open Latitude.Dawn (Done)

def full (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  decide (b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    batch (window i j polar) (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem fullLift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : full i j a b polar ss = true) : Done a b i j := by
  intro p t E hp hq ht hi hc he
  obtain ⟨v,test⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨_,g⟩ := of_decide_eq_true v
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
  refine sail_paid hp hq ht pass ?_ ?_ ?_ he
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


open Starter (pieces)


def shore (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    let start := pieces n (h/4) 0 (1/5000) ++ pieces n (h/4) (1/5000) (1/2000) ++
      pieces n (h/4) (1/2000) (1/1000) ++ pieces n (h/4) (1/1000) (1/500)
    if B.b then start ++ pieces n h (1/500) (1/100) ++
      pieces (n-1) (2*h) (1/100) (9/100) ++
      pieces 1 32 (9/100) (3/10) ++ pieces 0 40 (3/10) 1
    else start ++ pieces n (h/2) (1/500) (1/100) ++
      pieces (n-1) (3*h/2) (1/100) (3/40) ++
      pieces 1 22 (3/40) (3/10) ++ pieces 0 30 (3/10) 1
  else
    pieces 3 4 0 (1/500) ++ pieces 2 6 (1/500) (3/100) ++
      pieces 0 24 (3/100) B.span

def closeWarm : Values :=
  let a : Array ℤ := #[36871371536,37412094257,35467977738,192053377214,199777788533,194559969809,186623523450,192425542339,184495817957,235305277997,240429784586,235753274875,14175132777,14162519498,13924979732,378264780304,391355421581,380455642956,139168405697,144767321206,141267904700,332381292229,332631634620,332813499630,999550372448,1000000000000,998830455858,106708625131,109299517250,104209937221,46477087169,47458710310,45180396496,26021954624,26530413794,25275735113,24947177111,25344604403,24547265306,49909776541,50032931258,49904120384,33385449161,33370059118,33363527338,27032328061,27030808312,27025781141,152898506,152898506,152898506,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12201,12200,12200,12200]
  create fun i => toQ (a[3*i.1.val+i.2.2.val]?.getD 1)

def narrow (b : ℚ) (n h j k : ℕ) : RunRow := ⟨b,shore n h,j,k,closeWarm⟩

end Chart.First.Inland.Arch
end
end N18.Interpolation.LabelLaw.Ball

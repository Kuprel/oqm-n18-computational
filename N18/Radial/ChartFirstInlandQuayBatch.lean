import N18.Radial.ChartFirstInlandQuayProof
import N18.Radial.ChartFirstInlandKetchProof
import N18.Radial.ChartFirstInlandTackRows
import N18.Radial.ChartFirstInlandPreload

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.QuayBatch
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


open Latitude.Dawn

structure Setup where
  low : List TinyNative.Patch
  high : List TinyNative.Patch
  rates : TinyNative.Delta.Rates
  cache : PairedRates.Bundle

def rates (m : Bool) : Setup :=
  let d := TinyNative.stash Native.table
  let lo := lowPairs.map (Pole.Native.entry true)
  let hi := highPairs.map (Pole.Native.entry false)
  let k := Inland.Shared.books ((window 0 0 m).slab 0 0)
  ⟨lo.map (TinyNative.Entry.patch d.val),hi.map (TinyNative.Entry.patch d.val),
    k,PairedRates.prepare k⟩

def start (A : Setup) (C : Belt) : TinyNative.Delta.Directed.Wind × Paired.Bounds :=
  let v := C.slab 0 0
  let s := TinyNative.Twin.store A.low A.high (v.c₁/(3/50)) (v.c₂/(3/50))
  let u := TinyNative.Twin.pair s
  (⟨(TinyNative.Twin.signed s).read,(TinyNative.Twin.full s).read,
    ⟨(TinyNative.stash Native.table).val,u.full.read,(TinyNative.stash Pole.tariff).val,
      (TinyNative.stash Wing.capacity).val,v.baseFrame,A.rates,corridors (fun _ => [])⟩⟩,u)

theorem start_eq (i j : ℕ) (m : Bool) :
    start (rates m) (window i j m) = Crosswind.cache (window i j m) := by
  simp only [start,rates,Inland.Shared.books_eq,Crosswind.cache,TinyNative.Twin.combined,TinyNative.Twin.plot]
  all_goals rfl

open Tiny.Arch.Fleet Tiny.Arch.Directed
open Tack (Choice)

def bid (V : Cells) (v : TinyNative.Vec) (a w : Values) (js : Cached.Bookings)
    (f : Shelf ℤ) (r : Values) (q : Prism.Profile) :=
  if q.pieces.isEmpty then schurTest V w (Propel.spin V w r) r
  else
    let b := Prism.diagonal V w r q.base
    let M := Offset.candidate V w r b
    every (fun i => decide (0 < TinyNative.Delta.entry w i ∧ 0 < TinyNative.Delta.entry r i)) &&
      Quay.certify V v M w r (Reuse.tables js f w M.D a) q.pieces

theorem bid_eq : bid = Tack.bid := by
  funext V v a w js f r q
  simp only [bid,Tack.bid,Quay.certify_eq]

def nominate (U L R : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Prism.Profile) :=
  let w := Ketch.steps U a ys n q.warm
  let js := Transit.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  bid L v a w js f r q && bid R v a w js f r q

def single (U V : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Prism.Profile) :=
  let w := Ketch.steps U a ys n q.warm
  let js := Transit.arrange ys w
  let f := Cached.balances js a
  let r := Cached.quotes f
  bid V v a w js f r q

def select (U L R : Cells) (v : TinyNative.Vec) (a : Values)
    (ys : List TinyNative.Delta.Block) (n : ℕ) (q : Choice) :=
  match q.2 with
  | none => nominate U L R v a ys n q.1
  | some z => single U L v a ys n q.1 && single U R v a ys n z

theorem select_eq : select = Tack.select := by
  funext U L R v a ys n q
  simp only [select,Tack.select,nominate,single,Tack.nominate,Tack.single,Ketch.steps_eq,
    Transit.arrange_eq,bid_eq]
  rfl

def check (z : PairedRates.Bundle) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let bs := Ketch.board d
  let v := contract d.kernel a
  let p := (Fjord.front x bs).funded v
  let vs := Ketch.stock z d p bs
  let zs := Passage.retainedClips d j vs
  let ys := Sail.trim (Upfront.late v) (zs.map Clip.decode)
  decide (0 < basic d.frame) && TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes L && TinyNative.Cap.allowed d.nodes R &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && qs.any (select d.kernel L R d.t a ys n)

theorem check_eq (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :
    check (PairedRates.prepare x.desk.rates) x L R a j n qs = Tack.check x L R a j n qs := by
  simp only [check,Tack.check,Ketch.board_eq,Ketch.stock_eq,select_eq,Passage.retainedClips_eq,Mark.retainedClips_eq]

variable (credit : Values) (qs : List Choice) (C : Belt)

def scan (z : PairedRates.Bundle) (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && check z y L R credit s.steps s.turns qs) &&
      scan z b x L R s.stop ss

theorem scan_eq (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (L R : Cells)
    (a : ℚ) (ss : List RunRow) :
    scan credit qs C (PairedRates.prepare x.desk.rates) b x L R a ss = Tack.scan credit qs C b x L R a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    have h : check (PairedRates.prepare x.desk.rates) y L R credit s.steps s.turns qs =
        Tack.check y L R credit s.steps s.turns qs := check_eq ..
    rw [scan,Tack.scan,h,ih]

structure Sample where
  credit : Values
  nominees : List Tack.Choice
  rows : List RunRow

def trial (A : Setup) (i j a b : ℕ) (m : Bool) (s : Sample) :=
  let C := window i j m
  let r := start A C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if m then 990000 ≤ a else b ≤ 990000)) &&
    scan s.credit s.nominees C A.cache (1000000-(a:ℚ)) r.1 r.2.low.read r.2.high.read
      (1000000-(b:ℚ)) s.rows

theorem trialLift {i j a b : ℕ} {m : Bool} {s : Sample}
    (h : trial (rates m) i j a b m s = true) : Done a b i j := by
  apply Tack.fastLift s.credit s.nominees (polar:=m) (ss:=s.rows)
  have e : (rates m).cache = PairedRates.prepare (start (rates m) (window i j m)).1.desk.rates := rfl
  dsimp only [trial] at h
  rw [e,scan_eq,start_eq] at h
  exact h

def assess (A : Setup) (a b i : ℕ) (m : Bool) (base : Sample) :
    ℕ → List (ℕ × Sample) → Bool
  | j,[] => trial A i j a b m base
  | j,x::xs => trial A x.1 j a b m x.2 && assess A a b i m base x.1 xs

def full (i j a b : ℕ) (m : Bool) (base : Sample) (xs : List (ℕ × Sample)) :=
  assess (rates m) a b i m base j xs

theorem fullLift {i j a b : ℕ} {m : Bool} {base : Sample} {xs : List (ℕ × Sample)}
    (h : full i j a b m base xs = true) : Done a b i j := by
  unfold full at h
  induction xs generalizing j with
  | nil =>
    rw [assess] at h
    exact trialLift h
  | cons x xs ih =>
    rw [assess] at h
    obtain ⟨k,r⟩ := (Bool.and_eq_true ..).mp h
    exact across (ih r) (trialLift k)

end Chart.First.Inland.QuayBatch
end
end N18.Interpolation.LabelLaw.Ball

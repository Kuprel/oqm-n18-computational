import N18.Radial.ChartFirstInlandMastProof
import N18.Radial.ChartFirstInlandYawRows
import N18.Radial.ChartFirstInlandKetchProof
import N18.Radial.ChartFirstInlandTackRows
import N18.Radial.ChartFirstInlandPreload

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.MastBatch
open Tiny Bank Mesh Phase Schur Threshold N18.Interpolation.LabelLaw.Ball.Offers
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Tiny.Cap.FastCheck
open Inland.Arch (window)
open TinyNative.Delta.Quick

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


open Latitude.Dawn
open TackBatch (Setup)
open Tack (Choice)

def check (z : PairedRates.Bundle) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :=
  let d := x.desk
  let bs := Sky.board d.frame (Quick.precompute d)
  let v := contract d.kernel a
  let p := (Port.front x bs).funded v
  let vs := Mast.harbor z d p bs
  let zs := Passage.retainedClips d j vs
  let ys := Sail.trim (Upfront.late v) (zs.map Clip.decode)
  TinyNative.Cap.allowed d.nodes x.full && d.allowed &&
    TinyNative.Cap.allowed d.nodes L && TinyNative.Cap.allowed d.nodes R &&
    every (fun i => decide (0 ≤ TinyNative.Delta.entry a i)) && p.check &&
    vs.all Clip.ok && checkBlocks ys && qs.any (QuayBatch.select d.kernel L R d.t a ys n)

theorem check_eq (x : TinyNative.Delta.Directed.Wind) (L R : Cells) (a : Values)
    (j n : ℕ) (qs : List Choice) :
    check (PairedRates.prepare x.desk.rates) x L R a j n qs = Yaw.check x L R a j n qs := by
  simp only [check,Yaw.check,Mast.harbor_eq]

variable (credit : Values) (qs : List Choice) (C : Belt)

def scan (z : PairedRates.Bundle) (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (L R : Cells) : ℚ → List RunRow → Bool
  | a,[] => decide (b ≤ a)
  | a,s::ss =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    (usable s.path && check z y L R credit s.steps s.turns qs) &&
      scan z b x L R s.stop ss

theorem scan_eq (b : ℚ) (x : TinyNative.Delta.Directed.Wind) (L R : Cells)
    (a : ℚ) (ss : List RunRow) :
    scan credit qs C (PairedRates.prepare x.desk.rates) b x L R a ss = Yaw.scan credit qs C b x L R a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    let y := x.withRow (C.slab a s.stop).baseFrame (corridors s.path)
    have h : check (PairedRates.prepare x.desk.rates) y L R credit s.steps s.turns qs =
        Yaw.check y L R credit s.steps s.turns qs := check_eq ..
    rw [scan,Yaw.scan,h,ih]

structure Sample where
  credit : Values
  nominees : List Tack.Choice
  rows : List RunRow

def trial (A : Setup) (i j a b : ℕ) (m : Bool) (s : Sample) :=
  let C := window i j m
  let r := TackBatch.start A C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if m then 990000 ≤ a else b ≤ 990000)) &&
    scan s.credit s.nominees C A.cache (1000000-(a:ℚ)) r.1 r.2.low.read r.2.high.read
      (1000000-(b:ℚ)) s.rows

theorem trialLift {i j a b : ℕ} {m : Bool} {s : Sample}
    (h : trial (TackBatch.rates m) i j a b m s = true) : Done a b i j := by
  apply Yaw.fastLift s.credit s.nominees (polar:=m) (ss:=s.rows)
  have e : (TackBatch.rates m).cache = PairedRates.prepare (TackBatch.start (TackBatch.rates m) (window i j m)).1.desk.rates := rfl
  dsimp only [trial] at h
  rw [e,scan_eq,TackBatch.start_eq] at h
  exact h

def assess (A : Setup) (a b i : ℕ) (m : Bool) (base : Sample) :
    ℕ → List (ℕ × Sample) → Bool
  | j,[] => trial A i j a b m base
  | j,x::xs => trial A x.1 j a b m x.2 && assess A a b i m base x.1 xs

def full (i j a b : ℕ) (m : Bool) (base : Sample) (xs : List (ℕ × Sample)) :=
  assess (TackBatch.rates m) a b i m base j xs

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

end Chart.First.Inland.MastBatch
end
end N18.Interpolation.LabelLaw.Ball

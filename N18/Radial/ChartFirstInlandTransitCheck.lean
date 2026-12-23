import N18.Radial.ChartFirstInlandTransitProof
import N18.Radial.ChartFirstInlandGrouped

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.TransitCheck
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Inland.Arch (window)

open N18.Radial.TinyNative.Delta.Quick

def choose (U : TinyNative.Cells) (L R : Desk) (ys : List TinyNative.Delta.Block) :
    ℕ → Values → Bool
  | 0,w => Propel.bid L R w (Quick.Transit.charges ys w)
  | k+1,w =>
    let r := Quick.Transit.charges ys w
    Propel.bid L R w r || choose U L R ys k (nextWeights U w r)

theorem choose_eq (U : TinyNative.Cells) (L R : Desk) (ys : List TinyNative.Delta.Block)
    (n : ℕ) (w : Values) : choose U L R ys n w = Propel.tryWeights U L R ys n w := by
  induction n generalizing w with
  | zero => simp only [choose,Propel.tryWeights,Quick.Transit.charges_eq]
  | succ n ih => simp only [choose,Propel.tryWeights,Quick.Transit.charges_eq,ih]

def cover (r : PairedRates.Bundle) (x L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := Fees.chargeFor x ts
  let bs := PairedRates.stock r x p
  let ys := (Quick.Passage.retainedClips x n bs).map Clip.decode
  x.allowed && checkCharge p && bs.all Clip.ok && choose x.kernel L R ys m z

theorem cover_eq (x L R : Desk) (n m : ℕ) (z : Values) :
    cover (PairedRates.prepare x.rates) x L R n m z = Reduced.cover x L R n m z := by
  simp only [cover,Reduced.cover,PairedRates.stock_eq,choose_eq,Quick.Passage.retainedClips_eq,Quick.Mark.retainedClips_eq]

variable (r : PairedRates.Bundle) (C : Belt) (x L R : Desk)

def one (a : ℚ) (s : RunRow) : Bool :=
  let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
  usable s.path && cover r y L R s.steps s.turns s.warm

/-- Keep the endpoint fixed when refining one slab. -/
def prefixRows (t : ℚ) : ℚ → List RunRow → Bool
  | a,[] => decide (a = t)
  | a,s::ss => one r C x L R a s && prefixRows t s.stop ss


theorem one_eq (a : ℚ) (s : RunRow) : one (PairedRates.prepare x.rates) C x L R a s = Reduced.one C x L R a s := by
  let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
  exact congrArg (fun b => usable s.path && b) (cover_eq y L R s.steps s.turns s.warm)

theorem prefix_eq (t a : ℚ) (ys : List RunRow) :
    prefixRows (PairedRates.prepare x.rates) C x L R t a ys = Reduced.prefixRows C x L R t a ys := by
  induction ys generalizing a with
  | nil => rfl
  | cons s ss ih => rw [prefixRows,Reduced.prefixRows,one_eq,ih]

def scan (b : ℚ) : ℚ → List Adaptive.Trial → Bool
  | a,[] => decide (b ≤ a)
  | a,q::qs =>
    scan b q.1.stop qs && (one r C x L R a q.1 || prefixRows r C x L R q.1.stop a q.2)


theorem scan_eq (b a : ℚ) (qs : List Adaptive.Trial) :
    scan (PairedRates.prepare x.rates) C x L R b a qs = Reduced.scan C x L R b a qs := by
  induction qs generalizing a with
  | nil => rfl
  | cons q qs ih => rw [scan,Reduced.scan,one_eq,prefix_eq,ih]

open Inland.Shared (Input Segment Cut ready install rows_eq ready_eq install_eq)
open Latitude.Dawn

def trial (S : Input) (i j a b : ℕ) (polar : Bool) (qs : List Adaptive.Trial) :=
  let C := window i j polar
  let r := ready S C
  let x := install S C r.full
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    scan S.rows C x (Sole.dummy x r.low.read) (Sole.dummy x r.high.read)
      (1000000-(a:ℚ)) (1000000-(b:ℚ)) qs

theorem trial_eq (i j a b : ℕ) (m : Bool) (qs : List Adaptive.Trial) :
    trial (Inland.Shared.prepare m) i j a b m qs = PairedSolver.fast i j a b m qs := by
  simp only [trial,ready_eq,install_eq,PairedSolver.fast]
  all_goals rw [rows_eq m i j (HalfPair.split (window i j m)).full,scan_eq,PairedSolver.scan_eq]


def panel (S : Input) (i j a b : ℕ) (m : Bool) (p : Segment) :=
  trial S i j a b m p.tests ||
    let h := (i+j)/2
    p.split && trial S i h a b m p.tests && trial S h j a b m p.tests

theorem panelLift {i j a b : ℕ} {m : Bool} {p : Segment}
    (h : panel (Inland.Shared.prepare m) i j a b m p = true) : Done a b i j := by
  simp only [panel,trial_eq,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h|⟨⟨_,h⟩,g⟩
  · exact PairedSolver.fastLift h
  exact across (PairedSolver.fastLift h) (PairedSolver.fastLift g)

def assess (S : Input) (a b i : ℕ) (m : Bool) (base : Segment) : ℕ → List Cut → Bool
  | j,[] => panel S i j a b m base
  | j,x::xs => panel S x.1 j a b m x.2 && assess S a b i m base x.1 xs

def full (i j a b : ℕ) (m : Bool) (base : Segment) (xs : List Cut) :=
  assess (Inland.Shared.prepare m) a b i m base j xs

theorem fullLift {i j a b : ℕ} {m : Bool} {base : Segment} {xs : List Cut}
    (h : full i j a b m base xs = true) : Done a b i j := by
  unfold full at h
  induction xs generalizing j with
  | nil =>
    rw [assess] at h
    exact panelLift h
  | cons x xs ih =>
    rw [assess] at h
    obtain ⟨k,r⟩ := (Bool.and_eq_true ..).mp h
    exact across (ih r) (panelLift k)

end Chart.First.Inland.TransitCheck
end
end N18.Interpolation.LabelLaw.Ball

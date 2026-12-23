import N18.Radial.ChartFirstInlandSole
import N18.Radial.ChartFirstInlandPairedRatesProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.PairedSolver
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Inland.Arch (window)

open N18.Radial.TinyNative.Delta.Quick

def cover (r : PairedRates.Bundle) (x L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := Fees.chargeFor x ts
  let bs := PairedRates.stock r x p
  let ys := (Quick.Mark.retainedClips x n bs).map Clip.decode
  x.allowed && checkCharge p && bs.all Clip.ok && Propel.tryWeights x.kernel L R ys m z

theorem cover_eq (x L R : Desk) (n m : ℕ) (z : Values) :
    cover (PairedRates.prepare x.rates) x L R n m z = Reduced.cover x L R n m z := by
  simp only [cover,Reduced.cover,PairedRates.stock_eq]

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

def fast (i j a b : ℕ) (polar : Bool) (qs : List Adaptive.Trial) :=
  let C := window i j polar
  let r := HalfPair.split C
  let x := Propel.install C r.full
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    scan (PairedRates.prepare x.rates) C x (Sole.dummy x r.low.read) (Sole.dummy x r.high.read)
      (1000000-(a:ℚ)) (1000000-(b:ℚ)) qs

theorem fast_eq (i j a b : ℕ) (polar : Bool) (qs : List Adaptive.Trial) :
    fast i j a b polar qs = Sole.fast i j a b polar qs := by
  simp only [fast,Sole.fast]
  rw [scan_eq]

theorem fastLift {i j a b : ℕ} {polar : Bool} {qs : List Adaptive.Trial}
    (h : fast i j a b polar qs = true) : Latitude.Dawn.Done a b i j := by
  rw [fast_eq] at h
  exact Sole.fastLift (polar := polar) (qs := qs) h

end Chart.First.Inland.PairedSolver
end
end N18.Interpolation.LabelLaw.Ball

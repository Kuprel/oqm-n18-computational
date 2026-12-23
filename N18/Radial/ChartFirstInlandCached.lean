import N18.Radial.ChartFirstInlandAdaptive
import N18.Radial.ChartFirstInlandBoundsProof
import N18.Radial.ChartFirstInlandQuotesProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Cached
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Inland.Arch (window)

open N18.Radial.TinyNative.Delta.Quick

def cover (x L R : Desk) (n m : ℕ) (z : Values) :=
  let ts := precompute x
  let p := Fees.chargeFor x ts
  let bs := Quick.Strata.stockFor x p
  let ys := (Quick.Bounds.retainedClips x n bs).map Clip.decode
  x.allowed && checkCharge p && bs.all Clip.ok && Propel.tryWeights x.kernel L R ys m z

theorem cover_eq (x L R : Desk) (n m : ℕ) (z : Values) :
    cover x L R n m z = Propel.cover x L R n m z := by
  simp only [cover,Propel.cover,Quick.Strata.stockFor_eq,Outline.stockFor_eq,Quick.Bounds.retainedClips_eq,Incremental.retainedClips_eq]

variable (C : Belt) (x L R : Desk)

def one (a : ℚ) (s : RunRow) : Bool :=
  let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
  usable s.path && cover y L R s.steps s.turns s.warm

/-- Keep the endpoint fixed when refining one slab. -/
def prefixRows (t : ℚ) : ℚ → List RunRow → Bool
  | a,[] => decide (a = t)
  | a,s::ss => one C x L R a s && prefixRows t s.stop ss


theorem one_eq (a : ℚ) (s : RunRow) : one C x L R a s = Adaptive.one C x L R a s := by
  simp only [one,Adaptive.one,cover_eq]

theorem prefix_eq (t a : ℚ) (ys : List RunRow) :
    prefixRows C x L R t a ys = Adaptive.prefixRows C x L R t a ys := by
  induction ys generalizing a with
  | nil => rfl
  | cons s ss ih => rw [prefixRows,Adaptive.prefixRows,one_eq,ih]

def scan (b : ℚ) : ℚ → List Adaptive.Trial → Bool
  | a,[] => decide (b ≤ a)
  | a,q::qs =>
    scan b q.1.stop qs && (one C x L R a q.1 || prefixRows C x L R q.1.stop a q.2)


theorem scan_eq (b a : ℚ) (qs : List Adaptive.Trial) :
    scan C x L R b a qs = Adaptive.scan C x L R b a qs := by
  induction qs generalizing a with
  | nil => rfl
  | cons q qs ih => rw [scan,Adaptive.scan,one_eq,prefix_eq,ih]

def fast (i j a b : ℕ) (polar : Bool) (qs : List Adaptive.Trial) :=
  let C := window i j polar
  let r := HalfPair.split C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    scan C (Propel.install C r.full)
      (Propel.install ⟨C.l,C.l,true⟩ r.low)
      (Propel.install ⟨C.u,C.u,true⟩ r.high)
      (1000000-(a:ℚ)) (1000000-(b:ℚ)) qs

theorem fastLift {i j a b : ℕ} {polar : Bool} {qs : List Adaptive.Trial}
    (h : fast i j a b polar qs = true) : Latitude.Dawn.Done a b i j := by
  simp only [fast,scan_eq] at h
  exact Adaptive.fastLift (polar := polar) (qs := qs) h

end Chart.First.Inland.Cached
end
end N18.Interpolation.LabelLaw.Ball

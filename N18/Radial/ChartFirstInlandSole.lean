import N18.Radial.ChartFirstInlandReduced

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
noncomputable section

namespace Chart.First.Inland.Sole
open Tiny.Arch N18.Radial.TinyNative.Delta
open N18.Interpolation.LabelLaw.Ball.Offers
open Quick

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

open Tiny.Pole
open Inland.Arch (window)
open Tiny (Circle)

def dummy (x : Desk) (K : TinyNative.Cells) : Desk := { x with kernel := K }

private theorem bid_eq {L R U V : Desk}
    (h₁ : L.nodes = U.nodes) (h₂ : R.nodes = V.nodes)
    (h₃ : L.kernel = U.kernel) (h₄ : R.kernel = V.kernel) (w r : Values) :
    Propel.bid L R w r = Propel.bid U V w r := by
  simp only [Propel.bid,Desk.allowed,h₁,h₂,h₃,h₄]

variable {L R U V : Desk} (h₁ : L.nodes = U.nodes) (h₂ : R.nodes = V.nodes)
  (h₃ : L.kernel = U.kernel) (h₄ : R.kernel = V.kernel)

include h₁ h₂ h₃ h₄

private theorem try_eq (K : TinyNative.Cells) (ys : List TinyNative.Delta.Block)
    (n : ℕ) (z : Values) :
    Propel.tryWeights K L R ys n z = Propel.tryWeights K U V ys n z := by
  induction n generalizing z with
  | zero => simp only [Propel.tryWeights,bid_eq h₁ h₂ h₃ h₄]
  | succ n ih => simp only [Propel.tryWeights,bid_eq h₁ h₂ h₃ h₄,ih]

private theorem one_eq (C : Belt) (x : Desk) (a : ℚ) (s : RunRow) :
    Reduced.one C x L R a s = Reduced.one C x U V a s := by
  simp only [Reduced.one,Reduced.cover,try_eq h₁ h₂ h₃ h₄]

private theorem prefix_eq (C : Belt) (x : Desk) (t a : ℚ) (ss : List RunRow) :
    Reduced.prefixRows C x L R t a ss = Reduced.prefixRows C x U V t a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih => rw [Reduced.prefixRows,Reduced.prefixRows,one_eq h₁ h₂ h₃ h₄,ih]

private theorem scan_eq (C : Belt) (x : Desk) (b a : ℚ) (ss : List Adaptive.Trial) :
    Reduced.scan C x L R b a ss = Reduced.scan C x U V b a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    rw [Reduced.scan,Reduced.scan,one_eq h₁ h₂ h₃ h₄,prefix_eq h₁ h₂ h₃ h₄,ih]

omit h₁ h₂ h₃ h₄

def fast (i j a b : ℕ) (polar : Bool) (qs : List Adaptive.Trial) :=
  let C := window i j polar
  let r := HalfPair.split C
  let x := Propel.install C r.full
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    Reduced.scan C x (dummy x r.low.read) (dummy x r.high.read)
      (1000000-(a:ℚ)) (1000000-(b:ℚ)) qs

theorem fast_eq (i j a b : ℕ) (polar : Bool) (qs : List Adaptive.Trial) :
    fast i j a b polar qs = Reduced.fast i j a b polar qs := by
  simp only [fast,Reduced.fast]
  congr 1
  apply scan_eq <;> rfl

theorem fastLift {i j a b : ℕ} {polar : Bool} {qs : List Adaptive.Trial}
    (h : fast i j a b polar qs = true) : Latitude.Dawn.Done a b i j := by
  rw [fast_eq] at h
  exact Reduced.fastLift (polar := polar) (qs := qs) h

end Chart.First.Inland.Sole
end
end N18.Interpolation.LabelLaw.Ball

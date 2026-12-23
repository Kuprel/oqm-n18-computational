import N18.Radial.ChartMidSprint

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Trailing

def clean : List Track → List Track
  | [] => []
  | x::xs =>
    let rest := clean xs
    if rest.isEmpty ∧ x.pole = 0 ∧ x.tangent = 0 ∧ x.ring = 0 ∧ x.tilt = 0
    then [] else x::rest

theorem zero (a : ℤ) : product 0 a = 0 := by
  dsimp only [product]
  split
  · next h =>
    rw [nat_product h.1 h.2]
    simp
  · simp

theorem clean_ok (x : ℤ) (l : List Track) (a b : ℤ) :
    accumulate x (clean l) a b = accumulate x l a b := by
  induction l generalizing a b with
  | nil => rfl
  | cons p ps ih =>
    rw [clean,accumulate,← ih]
    split
    · next h =>
      have e := List.isEmpty_iff.mp h.1
      simp [e,accumulate,combine,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,zero]
    · rfl

open Limb (Prepared compress store trace_ok)

def prepare (a : Axis) : Prepared := ⟨a,(clean a.data).map compress⟩

theorem feed_eq (a : Axis) (x : ℤ) :
    Limb.feed (prepare a) x = sample a.data x := by
  have h := trace_ok (store (clamp x)) (clean a.data)
    (show Limb.Stores 144115188075855872 unit from fun _ => rfl) (store (clamp x))
  rw [clean_ok] at h
  exact h.correct

theorem probe_eq (a b : Axis) (x y : Circle) :
    Limb.probe (prepare a) (prepare b) x y = atAngles a b x y := by
  simp only [Limb.probe,Limb.Prepared.point,feed_eq]
  rfl

theorem sampleGrid_eq {n : ℕ} (a b : Axis) (x y : Knots n Circle) :
    Limb.sampleGrid (prepare a) (prepare b) x y = tabulate a b x y := by
  simp only [Limb.sampleGrid,probe_eq,tabulate]

theorem tables_eq {n : ℕ} (a b : Axis) (x y : Knots n Circle)
    (w : Cache n ℤ) (roles : Four Role) :
    Direct.tables (prepare a) (prepare b) x y w roles =
      Direct.tables (Limb.prepare a) (Limb.prepare b) x y w roles := by
  simp only [Direct.tables,Swift.sample_eq,sampleGrid_eq,Limb.sampleGrid_eq]

end Trailing

end N18.Radial.MidCalc

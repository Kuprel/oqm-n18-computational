import N18.Radial.ChartFirstInlandHalfPair

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Adaptive
open Tiny.Arch Tiny.Pole N18.Radial.TinyNative.Delta
open Inland.Arch (window)

variable (C : Belt) (x L R : Desk)

def one (a : ℚ) (s : RunRow) : Bool :=
  let y := { x with frame := (C.slab a s.stop).baseFrame, lanes := corridors s.path }
  usable s.path && Propel.cover y L R s.steps s.turns s.warm

/-- Keep the endpoint fixed when refining one slab. -/
def prefixRows (t : ℚ) : ℚ → List RunRow → Bool
  | a,[] => decide (a = t)
  | a,s::ss => one C x L R a s && prefixRows t s.stop ss

theorem attach {a t b : ℚ} {ys zs : List RunRow}
    (h : prefixRows C x L R t a ys = true)
    (e : Propel.run C b x L R t zs = true) :
    Propel.run C b x L R a (ys ++ zs) = true := by
  induction ys generalizing a with
  | nil =>
    rw [prefixRows] at h
    have h' := of_decide_eq_true h
    subst a
    exact e
  | cons s ss ih =>
    rw [prefixRows, Bool.and_eq_true] at h
    rw [List.cons_append, Propel.run, Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

abbrev Trial := RunRow × List RunRow

/-- Try the more delicate slabs first. A coarser success skips the
local refinement, which may use a different route or additional stops. -/
def scan (b : ℚ) : ℚ → List Trial → Bool
  | a,[] => decide (b ≤ a)
  | a,q::qs =>
    scan b q.1.stop qs && (one C x L R a q.1 || prefixRows C x L R q.1.stop a q.2)

theorem certified {a b : ℚ} {qs : List Trial}
    (h : scan C x L R b a qs = true) :
    ∃ ts, Propel.run C b x L R a ts = true := by
  induction qs generalizing a with
  | nil =>
    rw [scan] at h
    exact ⟨[],h⟩
  | cons q qs ih =>
    rw [scan, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨ts,p⟩ := ih h.1
    rcases h.2 with u|u
    · refine ⟨q.1::ts,?_⟩
      rw [Propel.run,Bool.and_eq_true]
      exact ⟨u,p⟩
    exact ⟨q.2 ++ ts,attach C x L R u p⟩

def fast (i j a b : ℕ) (polar : Bool) (qs : List Trial) :=
  let C := window i j polar
  let r := HalfPair.split C
  decide (j ≤ 60000 ∧ b ≤ 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    scan C (Propel.install C r.full)
      (Propel.install ⟨C.l,C.l,true⟩ r.low)
      (Propel.install ⟨C.u,C.u,true⟩ r.high)
      (1000000-(a:ℚ)) (1000000-(b:ℚ)) qs

theorem fastLift {i j a b : ℕ} {polar : Bool} {qs : List Trial}
    (h : fast i j a b polar qs = true) : Latitude.Dawn.Done a b i j := by
  simp only [fast,Bool.and_eq_true] at h
  obtain ⟨ts,e⟩ := certified _ _ _ _ h.2
  apply HalfPair.fastLift (polar := polar) (ss := ts)
  simp only [HalfPair.fast,Bool.and_eq_true]
  exact ⟨h.1,e⟩

end Chart.First.Inland.Adaptive
end
end N18.Interpolation.LabelLaw.Ball

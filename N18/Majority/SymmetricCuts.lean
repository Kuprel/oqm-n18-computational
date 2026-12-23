import N18.Majority.Pricing

/-! # The cut estimate for reflection-invariant sets -/
noncomputable section
namespace N18.Majority
open Harmonic (prob Mix)

variable {m n : ℕ} {a : Design m n} {c s t u : ℝ}
  {o : Corridor a c s} (w : Observation o t u) {f : Selection}

def Corridor.enclosed (o : Corridor a c s) (f : Selection) :=
  o.mix.u.avg (main o.l.law (realN a.g f) (realF a.g f))
    (main o.r.law (realN a.g f) (realF a.g f))

def Observation.selected [NeZero n] (w : Observation o t u) (f : Selection) :=
  northMass c s t u f.north + w.southMass f

theorem Control.accepted {δ a J W D p : ℝ} (h : Control δ a J W D)
    (hp : W ≤ p) (hq : 1-D ≤ p) : J ≤ p := by
  rcases lt_or_ge 0 δ with hδ|hδ
  · exact h.close hδ hp hq
  · exact (h.large (hδ.trans h.positive)).trans hq

variable [NeZero m] [NeZero n]
theorem Observation.symmetric_cut (hf : f.Ok) {p : ℝ}
    (hp : northMass c s t u (complement f.north) ≤ p)
    (hq : 1 - w.selected f ≤ p) : o.enclosed f ≤ p := by
  have h := w.control hf
  rw [a.exact_pair hf,a.exact_pair hf] at h
  exact h.accepted ((w.tab_lower hf).trans hp)
    ((sub_le_sub_left (w.exterior_upper hf) 1).trans hq)

#print axioms Observation.symmetric_cut
end N18.Majority

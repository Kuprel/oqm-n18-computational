import N18.Majority.Rays

/-! # Interpolating a pair law and tilts in a common physical coordinate system -/
noncomputable section
namespace N18.Majority
open Harmonic (Through Between extended Dir Mix prob quoteAt quote_mixed)
open Wheel

structure Corridor {m n : ℕ} (a : Design m n) (c s : ℝ) where
  l : Vertex
  r : Vertex
  feesL : String
  feesR : String
  left : Certified a.g l feesL a.rule
  right : Certified a.g r feesR a.rule
  close : adjoining a.b l.law r.law = true
  hedge : Fence.protects l.law r.law a.g feesL feesR = true
  mix : Between l.law.arc r.law.arc c s
  cs : c^2+s^2 = 1

structure Observation {m n : ℕ} {a : Design m n} {c s : ℝ} (o : Corridor a c s) (t u : ℝ) where
  tilt : Through (extended a.g.tilts) t u
  t0 : 0 ≤ t
  u0 : 0 ≤ u
  tu : t^2+u^2 = 1

namespace Observation
variable {m n : ℕ} {a : Design m n} {c s t u : ℝ} {o : Corridor a c s} (w : Observation o t u)

def corner (v : Vertex) (d : Dir) :=
  (v=o.l ∨ v=o.r) ∧ (d=w.tilt.p ∨ d=w.tilt.q)

def avg (f : Vertex → Dir → ℝ) :=
  o.mix.u.avg (w.tilt.u.avg (f o.l w.tilt.p) (f o.l w.tilt.q))
    (w.tilt.u.avg (f o.r w.tilt.p) (f o.r w.tilt.q))

theorem monotone {f g : Vertex → Dir → ℝ}
    (h : ∀ v d, w.corner v d → f v d ≤ g v d) : w.avg f ≤ w.avg g :=
  o.mix.u.mono (w.tilt.u.mono (h _ _ ⟨.inl rfl,.inl rfl⟩) (h _ _ ⟨.inl rfl,.inr rfl⟩))
    (w.tilt.u.mono (h _ _ ⟨.inr rfl,.inl rfl⟩) (h _ _ ⟨.inr rfl,.inr rfl⟩))

theorem fixed (x : ℝ) : w.avg (fun _ _ => x) = x := by simp only [avg,Mix.same]
theorem add (f g : Vertex → Dir → ℝ) :
    w.avg (fun v d => f v d + g v d) = w.avg f + w.avg g := by simp only [avg,Mix.add]
theorem mul (k : ℝ) (f : Vertex → Dir → ℝ) :
    w.avg (fun v d => k*f v d) = k*w.avg f := by simp only [avg,Mix.const_mul]
theorem scalar (k : ℝ) (f : Vertex → Dir → ℝ) :
    w.avg (fun v d => f v d*k) = w.avg f*k := by simp only [avg,Mix.mul]
theorem combine (k : Mix) (f g : Vertex → Dir → ℝ) :
    w.avg (fun v d => k.avg (f v d) (g v d)) = k.avg (w.avg f) (w.avg g) := by
  simp only [avg,Mix.swap _ k]
theorem commute {α : Type} (A : Mean α) (f : Vertex → Dir → α → ℝ) :
    w.avg (fun v d => A (f v d)) = A (fun x => w.avg (fun v d => f v d x)) := by
  simp only [avg,A.avg]

theorem at_corner {v : Vertex} {d : Dir} (h : w.corner v d) :
    Setting a.g a.b c s t u v.law d := by
  have hl := o.left.accurate
  have hr := o.right.accurate
  have e := c_bounds hl hr o.mix
  have hv : Accurate v.law := by rcases h.1 with rfl|rfl <;> assumption
  have hd : d ∈ extended a.g.tilts := h.2.elim
    (fun k => k.symm ▸ w.tilt.pair.mem.1) (fun k => k.symm ▸ w.tilt.pair.mem.2)
  exact ⟨a.routes.expense,hv,List.all_eq_true.mp a.routes.incl _ hd,
    e.1.1,e.1.2,o.cs,e.2.1,e.2.2,w.tu,bias_span o.close o.mix (h.1.imp
      (congrArg Vertex.law) (congrArg Vertex.law)),
    tilt_support w.tilt w.tu a.routes.near a.routes.incl h.2⟩

variable [NeZero m] [NeZero n]
theorem control {f : Selection} (hf : f.Ok) :
    Control (prob a.g.delta) (a.threshold f)
      (o.mix.u.avg (a.confined o.l f) (a.confined o.r f))
      (o.mix.u.avg (w.tilt.u.avg (a.price o.feesL w.tilt.p f) (a.price o.feesL w.tilt.q f))
                   (w.tilt.u.avg (a.price o.feesR w.tilt.p f) (a.price o.feesR w.tilt.q f)))
      (w.avg (fun v d => a.cost v d f)) := by
  have a₁ := a.at_checked o.left w.tilt.pair.mem.1 hf
  have a₂ := a.at_checked o.left w.tilt.pair.mem.2 hf
  have b₁ := a.at_checked o.right w.tilt.pair.mem.1 hf
  have b₂ := a.at_checked o.right w.tilt.pair.mem.2 hf
  simpa only [Mix.same,avg] using (a₁.avg a₂ w.tilt.u).avg (b₁.avg b₂ w.tilt.u) o.mix.u

#print axioms at_corner
#print axioms control
end Observation
end N18.Majority

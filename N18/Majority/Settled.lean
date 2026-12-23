import N18.Majority.Debits

/-! # Integrating the charge on each triple -/
noncomputable section
namespace N18.Majority
open Wheel
open Harmonic (Dir Mix)

theorem Trace.distribution_ok (t : Trace) : t.distribution.Nonneg :=
  ⟨units_nn _,units_nn _,units_nn _,units_nn _,units_nn _,units_nn _,units_nn _⟩

variable {m n : ℕ} [NeZero n] {a : Design m n} {c s t u x : ℝ}
  {o : Corridor a c s} (b : Slice a x) (w : Observation o t u) {f : Selection}

theorem TraceGrid.assessed_limited (h : 500 ≤ n) (l : TraceGrid n) (g : Bool)
    (hf : f.Ok) (x : ℝ) : Limited (l.assessed h g f x) := by
  unfold assessed
  apply Limited.expect
  let r (i : CircleIx n) := (l.read g i).distribution.mass
  refine Limited.sandwich ((Limited.of_fintype r).pre
    (fun z : (CircleIx n × Offset n) × Fin 5 => rounded z.1 z.2)) ?_ ?_
  · intro z
    exact Weights.dot_nonneg (Trace.distribution_ok _) (hf.range _ _ _).1
  · intro z
    exact Weights.dot_le (Trace.distribution_ok _) (hf.range _ _ _)

namespace Slice
variable (f : Selection)

def taxed (v : Vertex) (d : Dir) (q : CircleIx n × Offset n) :=
  b.e.u.avg ((a.traceAt v d b.e.p).assessed a.hn d.flip f x q)
    ((a.traceAt v d b.e.q).assessed a.hn d.flip f x q)

variable {f}

omit [NeZero n] in
theorem taxed_eq (q : CircleIx n × Offset n) (f : Selection) :
    b.pool w q (fun r => r.distribution.dot (f.tests x b.angle (actual q))) =
    w.avg (fun v d => b.taxed f v d q) := by
  rw [b.expand]
  unfold taxed TraceGrid.assessed draw
  simp only [Mean.map_eq,angle,roll,read,Design.traceAt,b.e.link.roll]

theorem limited_tax (hf : f.Ok) :
    Limited (fun q => w.avg (fun v d => b.taxed f v d q)) := by
  refine w.limited (b.taxed f) fun v d _ => ?_
  exact Limited.avg b.e.u (TraceGrid.assessed_limited a.hn (a.traceAt v d b.e.p) d.flip hf x)
    (TraceGrid.assessed_limited a.hn (a.traceAt v d b.e.q) d.flip hf x)

theorem marginal_le (hf : f.Ok) (q : CircleIx n × Offset n) :
    b.marginal w q f ≤ w.avg (fun v d => b.taxed f v d q) :=
  (b.debit w q hf).trans_eq (b.taxed_eq w q f)

theorem limited_mass (hf : f.Ok) : Limited (fun q => b.marginal w q f) :=
  Limited.sandwich (b.limited_tax w hf)
    (fun q => add_nonneg (b.nonnegative w q hf true) (b.nonnegative w q hf false))
    (b.marginal_le w hf)

theorem pay (hf : f.Ok) (v : Vertex) (d : Dir) :
    1/3 * orbit n (b.taxed f v d) ≤ a.southCost v d f x := by
  unfold Design.southCost windowsF taxed
  rw [b.e.eval,Mean.avg,← b.e.u.const_mul]
  exact b.e.u.mono (a.receipt v d hf b.e.left x) (a.receipt v d hf b.e.right x)

theorem settled (hf : f.Ok) :
    1/3 * orbit n (fun q => b.marginal w q f) ≤ w.avg (fun v d => a.southCost v d f x) := by
  refine le_trans (mul_le_mul_of_nonneg_left ((orbit n).mono (b.limited_mass w hf)
    (b.limited_tax w hf) (b.marginal_le w hf)) (by norm_num)) ?_
  rw [← w.commute _ (b.taxed f),← w.mul]
  exact w.monotone fun v d _ => b.pay hf v d

#print axioms settled
end Slice
end N18.Majority

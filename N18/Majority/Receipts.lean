import N18.Majority.Shifted

/-! # Seven actual tests from five charged rows -/
noncomputable section
namespace N18.Majority
open Wheel Mean Family Real
open Harmonic (Dir)

def Weights.dot (w f : Weights) : ℝ :=
  w.s₁*f.s₁ + w.s₂*f.s₂ + w.s₃*f.s₃ + w.center*f.center +
    w.b₁*f.b₁ + w.b₂*f.b₂ + w.b₃*f.b₃

def Trace.distribution (t : Trace) : Weights :=
  ⟨units t.a,units t.b,units t.c,units t.total,units t.i,units t.j,units t.k⟩

def Selection.tests (u : Selection) (x χ θ : ℝ) : Weights :=
  ⟨u.partner lower x (θ-χ),u.partner lower x (θ+χ),u.partner Family.upper x θ,
    u.partner center x θ,u.partner side x (θ+χ),u.partner side x (-(θ-χ)),
    u.partner top x θ⟩

theorem Selection.Ok.tests_per (u : Selection) (h : u.Ok) (x χ : ℝ) :
    Function.Periodic (u.tests x χ) (2*π) := by
  intro t
  dsimp only [Selection.tests]
  rw [show t+2*π-χ = t-χ+2*π by ring,add_right_comm t (2*π) χ,
    show -(t-χ+2*π) = -(t-χ) - 2*π by ring,
    ((h.south lower).periodic x) _,((h.south lower).periodic x) _,
    ((h.south Family.upper).periodic x) _,((h.south center).periodic x) _,
    ((h.south side).periodic x) _,((h.south side).periodic x).sub_eq,
    ((h.south top).periodic x) _]

variable {m n : ℕ} [NeZero m] [NeZero n] (h : 500 ≤ n) (l : TraceGrid n) (s : Bool)
  {u : Selection}

def TraceGrid.assessed (u : Selection) (x : ℝ) (p : CircleIx n × Offset n) :=
  roundAt h p.2 fun j => (l.read s (rounded p j)).distribution.dot
    (u.tests x (rotation n l.z.roll) (actual p))

theorem TraceGrid.collect (hu : u.Ok) (x : ℝ) :
    orbit n (l.assessed h s u x) =
    onCircle h (fun θ => u.partner lower x (θ-rotation n l.z.roll)) (fun i => units (l.read s i).a) +
    onCircle h (fun θ => u.partner lower x (θ+rotation n l.z.roll)) (fun i => units (l.read s i).b) +
    onCircle h (u.partner Family.upper x) (fun i => units (l.read s i).c) +
    onCircle h (u.partner center x) (fun i => units (l.read s i).total) +
    onCircle h (fun θ => u.partner side x (θ+rotation n l.z.roll)) (fun i => units (l.read s i).i) +
    onCircle h (fun θ => u.partner side x (-(θ-rotation n l.z.roll))) (fun i => units (l.read s i).j) +
    onCircle h (u.partner top x) (fun i => units (l.read s i).k) := by
  let f (i : CircleIx n) (θ : ℝ) :=
    (l.read s i).distribution.dot (u.tests x (rotation n l.z.roll) θ)
  have hp (i : CircleIx n) : Function.Periodic (f i) (2*π) :=
    fun θ => congrArg ((l.read s i).distribution.dot) (hu.tests_per u x _ θ)
  refine (condition h f hp).trans ?_
  simp only [f,Selection.tests,Trace.distribution,Weights.dot,Mean.add,onCircle,
    (tube h _).mul]

namespace Design
variable (a : Design m n) (v : Vertex) (d : Dir)

omit [NeZero m] in
theorem receipt (hu : u.Ok) {p : Triple} (hp : p ∈ a.g.ts) (x : ℝ) :
    (1/3) * orbit n ((a.traceAt v d p).assessed a.hn d.flip u x) ≤
      a.partnerCost v d u x p := by
  let t := a.traceAt v d p
  have A := t.merged a.hn d.flip ((hu.south lower).periodic x) ((hu.south lower).range x)
  have B := (a.traceValid v d hp).paired a.hn d.flip ((hu.south side).periodic x)
  rw [TraceGrid.collect _ _ _ hu]
  have fee (k : Family) : a.feeF v d p k =
      fun i => units (t.cost k (i+opposite n d.flip)) := rfl
  simp only [partnerCost,families,Harmonic.total_cons,Harmonic.total_nil,Family.weight,fee,
    TraceGrid.cost,TraceGrid.read,t] at A B ⊢
  linarith only [A,B]

#print axioms receipt
end Design
end N18.Majority

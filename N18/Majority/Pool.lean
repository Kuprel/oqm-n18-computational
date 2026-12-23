import N18.Majority.Slice

/-! # Averaging transfers over all the rounding choices -/
noncomputable section
namespace N18.Majority
open Wheel
open Harmonic (Dir Mix)

def Mean.interpolate {α : Type} (r : Mix) (a b : Mean α) : Mean α where
  apply := {
    toFun := fun f => r.avg (a f) (b f)
    map_add' := by intro f g; simp only [map_add,r.add]
    map_smul' := by intro c f; simp only [map_smul,smul_eq_mul,RingHom.id_apply,r.const_mul] }
  norm c := by change r.avg (a (fun _ => c)) (b (fun _ => c)) = c; simp
  pos f h k := r.lower (a.pos _ h k) (b.pos _ h k)

def Trace.one (r : Trace) := units (r.a+r.j+r.k)
def Trace.two (r : Trace) := units (r.b+r.k+r.i)
def Trace.three (r : Trace) := units (r.c+r.i+r.j)

namespace Slice
variable {m n : ℕ} {a : Design m n} {c s t u x : ℝ}
  {o : Corridor a c s} (b : Slice a x) (w : Observation o t u) (q : CircleIx n × Offset n)

def draw (v : Vertex) (d : Dir) (p : Triple) :=
  (roundAt a.hn q.2).map (b.read v d p q)

def across (v : Vertex) (d : Dir) :=
  Mean.interpolate b.e.u (b.draw q v d b.e.p) (b.draw q v d b.e.q)

def pool : Mean Trace :=
  let H (v : Vertex) := Mean.interpolate w.tilt.u (b.across q v w.tilt.p) (b.across q v w.tilt.q)
  Mean.interpolate o.mix.u (H o.l) (H o.r)

theorem expand (f : Trace → ℝ) :
    b.pool w q f = w.avg (fun v d =>
      b.e.u.avg (b.draw q v d b.e.p f) (b.draw q v d b.e.q f)) := rfl

theorem pool_mono {f g : Trace → ℝ}
    (h : ∀ v d, w.corner v d → ∀ p, p=b.e.p ∨ p=b.e.q → ∀ i,
      f (b.read v d p q i) ≤ g (b.read v d p q i)) :
    b.pool w q f ≤ b.pool w q g := by
  rw [expand,expand]
  apply w.monotone
  intro v d hd
  have e (p : Triple) (hp : p=b.e.p ∨ p=b.e.q) :
      b.draw q v d p f ≤ b.draw q v d p g :=
    (roundAt a.hn q.2).finite_mono (h v d hd p hp)
  exact b.e.u.mono (e _ (.inl rfl)) (e _ (.inr rfl))

theorem pool_le {f : Trace → ℝ} {z : ℝ}
    (h : ∀ v d, w.corner v d → ∀ p, p=b.e.p ∨ p=b.e.q → ∀ i,
      f (b.read v d p q i) ≤ z) : b.pool w q f ≤ z :=
  (b.pool_mono w q (g:=fun _ => z) h).trans_eq ((b.pool w q).fixed _)

theorem pool_nn (f : Trace → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ b.pool w q f :=
  ((b.pool w q).fixed 0).ge.trans
    (b.pool_mono w q (f:=fun _ => 0) fun _ _ _ _ _ _ => h _)

variable [NeZero n] (v : Vertex) (d : Dir) {p : Triple}
theorem before (hp : p=b.e.p ∨ p=b.e.q) (i : Fin 5) :
    (b.read v d p q i).one =
      toll true a.g.south p.low v.law d (rounded q i - (b.roll:CircleIx n)) ∧
    (b.read v d p q i).two =
      toll true a.g.south p.low v.law d (rounded q i + (b.roll:CircleIx n)) ∧
    (b.read v d p q i).three = toll true a.g.south p.high v.law d (rounded q i) := by
  have z := (a.traceValid v d (mem hp)).fit (rounded q i+opposite n d.flip)
  simp only [read,TraceGrid.read,Trace.one,Trace.two,Trace.three,z.first,z.second,z.third]
  simp only [TraceGrid.low,TraceGrid.high,TraceGrid.r,Design.traceAt,Vertex.atTilt,light,same_roll hp,toll,payFor,amountFor,
    ↓reduceIte,add_zero,units,sub_add_eq_add_sub,add_right_comm (rounded q i) (b.roll:CircleIx n),
    and_true]

theorem draw_one (hp : p=b.e.p ∨ p=b.e.q) :
    b.draw q v d p Trace.one = averagedToll a.hn q
      (fun i => rounded q i - (b.roll:CircleIx n)) true a.g.south p.low v d :=
  (roundAt a.hn q.2).congr fun i => (b.before q v d hp i).1

theorem draw_two (hp : p=b.e.p ∨ p=b.e.q) :
    b.draw q v d p Trace.two = averagedToll a.hn q
      (fun i => rounded q i + (b.roll:CircleIx n)) true a.g.south p.low v d :=
  (roundAt a.hn q.2).congr fun i => (b.before q v d hp i).2.1

theorem draw_three (hp : p=b.e.p ∨ p=b.e.q) :
    b.draw q v d p Trace.three = averagedToll a.hn q (rounded q) true a.g.south p.high v d :=
  (roundAt a.hn q.2).congr fun i => (b.before q v d hp i).2.2

#print axioms pool_mono
#print axioms before
end Slice
end N18.Majority

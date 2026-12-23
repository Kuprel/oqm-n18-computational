import N18.Majority.Restricted

/-! # Disintegrating the verifier's outside charges -/
noncomputable section
namespace N18.Majority
open Wheel Mean
open Harmonic (total total_eq total_mul_left total_mul Dir)

namespace Design
variable {m n : ℕ} [NeZero m] [NeZero n] (a : Design m n) (v : Vertex) (d : Dir) (u : Selection)

def feeN (p : North) (i : CircleIx m) :=
  payFor false v.law d.pt p.b (raw a.g.north (i+opposite m d.flip))

def feeF (p : Triple) (k : Family) (i : CircleIx n) :=
  units ((a.traceAt v d p).cost k (i+opposite n d.flip))

def northCost (x : ℝ) := atHeight (windowsN a.g) northY x fun p =>
  onCircle a.hm (u.north x) (a.feeN v d p)

def partnerCost (x : ℝ) (p : Triple) := total families fun k =>
  k.weight * onCircle a.hn (u.partner k x) (a.feeF v d p k)

def southCost (x : ℝ) := atHeight (windowsF a.g) tripleY x (a.partnerCost v d u x)

variable {v d u}
omit [NeZero n] in
theorem chargeN (hv : v.law.Sane) (hd : Bounded d.pt) (hu : u.Ok) :
    due (a.listN v d u) = height (a.northCost v d u) := by
  rw [due,expect,listN,total_map]
  refine Eq.trans ?_ (rectangle a.hm a.routes.north hu.north (a.feeN v d))
  refine total_eq _ fun w hw => ?_
  rw [(a.lineN_ok hv hd hu hw).due]
  have e := (area_north a.routes.weights hw (a.routes.north.window hw)).area
  change w.point.h.weight * _ = _
  rw [e]
  rfl

omit [NeZero m] in
theorem charge_one (hv : v.law.Sane) (hd : Bounded d.pt) (hu : u.Ok)
    {w : Window Triple} (hw : w ∈ windowsF a.g) (k : Family) :
    ((a.lineF v d u w k).strip d.flip).avg (fun t => t.cost*t.part) =
    k.weight * rowValue a.hn w tripleY (u.partner k) (a.feeF v d w.point k) := by
  rw [(a.lineF_ok hv hd hu hw k).due]
  have e := k.area (area_triple a.routes.weights hw (a.routes.south.window hw))
  change (k.hat w.point).weight * _ = _
  rw [e,mul_assoc]
  have f := a.traceValid v d (Window.mem hw)
  simp only [lineF,f.price]
  rfl

omit [NeZero m] in
theorem chargeF (hv : v.law.Sane) (hd : Bounded d.pt) (hu : u.Ok) :
    due (a.listF v d u) = height (a.southCost v d u) := by
  rw [due,expect,listF,total_flat]
  unfold southCost atHeight
  rw [height.list]
  refine total_eq _ fun w hw => ?_
  rw [total_map]
  unfold partnerCost
  simp only [← total_mul_left,height.list]
  refine total_eq _ fun k _ => ?_
  rw [a.charge_one hv hd hu hw k,rowValue_eq _ (a.routes.south.window hw) (hu.south k),
    ← height.mul]
  exact height.congr fun x => mul_left_comm ..

omit [NeZero n] in
theorem northCost_limited (v : Vertex) (d : Dir) (hu : u.Ok) :
    Limited (a.northCost v d u) :=
  a.routes.north.limited (fun p x => onCircle a.hm (u.north x) (a.feeN v d p))
    fun _ _ => circle_limited _ hu.north _

omit [NeZero m] in
theorem southCost_limited (v : Vertex) (d : Dir) (hu : u.Ok) :
    Limited (a.southCost v d u) :=
  a.routes.south.limited (fun p x => a.partnerCost v d u x p) fun p _ =>
    Limited.list families (fun k x => k.weight * onCircle a.hn (u.partner k x) (a.feeF v d p k))
      fun k _ => (Limited.const _).mul (circle_limited _ (hu.south k) _)

#print axioms chargeN
#print axioms chargeF
end Design
end N18.Majority

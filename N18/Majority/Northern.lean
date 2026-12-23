import N18.Majority.Margins

/-! # Integrating the bound for northern sign tables -/
noncomputable section
namespace N18.Majority
open Wheel Real
open Harmonic (Dir Mix)
variable {m n : ℕ} [NeZero m] {a : Design m n} {c s t u : ℝ} {o : Corridor a c s}
  (w : Observation o t u) {f : Selection}

def northPart (c s t u : ℝ) (f : Test) (x : ℝ) :=
  longitude fun θ => latitude false c s t u x θ * f x θ

def northMass (c s t u : ℝ) (f : Test) := height (northPart c s t u f)

theorem north_bounded {f : Test} (hf : Admits false f) (c s t u : ℝ) :
    Limited fun x => northPart c s t u f (Int.fract x) := by
  unfold northPart
  apply Limited.expect
  exact (Limited.latitude_at false c s t u _ _ (fract_bounded.pre Prod.fst)
    (Limited.rad _)).mul (Limited.range fun p => hf.range _ _)

theorem latitude_per (j : Bool) (c s t u z : ℝ) :
    Function.Periodic (latitude j c s t u z) (2*π) := by
  intro θ
  simp only [latitude,spin,cos_add_two_pi]

theorem averaged_bounded {rs : List Harmonic.Ray} (j : Bool) (b : Band) (v : Vertex)
    (d : Dir) (h : 500 ≤ m) :
    Limited (fun p : CircleIx m × Offset m => averagedToll h p (rounded p) j rs b v d) :=
  by
    unfold averagedToll
    apply Limited.expect (fun p : CircleIx m × Offset m => roundAt h p.2)
      (fun (p : CircleIx m × Offset m) (k : Fin 5) => toll j rs b v.law d (rounded p k))
    exact (Limited.of_fintype (toll (m:=m) j rs b v.law d)).pre
      (fun z : (CircleIx m × Offset m) × Fin 5 => rounded z.1 z.2)

namespace Observation
theorem north_one (hf : f.Ok) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    northPart c s t u f.north x ≤ w.avg (fun v d => a.northCost v d f x) := by
  let e := a.routes.north.segment hx hx'
  let F (p : North) (v : Vertex) (d : Dir) (q : CircleIx m × Offset m) :=
    averagedToll a.hm q (rounded q) false a.g.north p.b v d
  let A (q : CircleIx m × Offset m) := f.north x (actual q)
  let R (v : Vertex) (d : Dir) (q : CircleIx m × Offset m) :=
    e.u.avg (F e.p v d q) (F e.q v d q) * A q
  have pe : Function.Periodic (fun θ => latitude false c s t u x θ * f.north x θ) (2*π) :=
    by
      intro y
      dsimp only
      rw [latitude_per _ _ _ _ _ _ y,hf.north.periodic x y]
  have li := (Limited.lat_angle false c s t u x).mul (hf.north.range x).limited
  have hA : Limited A := (hf.north.range x).limited.pre actual
  have hR (v d) : Limited (R v d) :=
    (Limited.avg _ (averaged_bounded (rs:=a.g.north) false e.p.b v d a.hm)
       (averaged_bounded (rs:=a.g.north) false e.q.b v d a.hm)).mul hA
  have hf' (v d) (p : North) :
      onCircle a.hm (f.north x) (a.feeN v d p) =
        orbit m (fun q => F p v d q*A q) := circle_eq _ (hf.north.periodic x) _
  have he (v d) : a.northCost v d f x = orbit m (R v d) := by
    unfold Design.northCost windowsN
    rw [e.eval,hf',hf']
    simp only [R,Mix.mul,← (orbit m).avg]
  unfold northPart
  rw [← orbit_actual (m:=m) pe li]
  simp only [he]
  rw [w.commute _ R]
  refine (orbit m).mono (li.pre actual) (w.limited R fun v d _ => hR v d) ?_
  intro q
  unfold R
  rw [w.scalar]
  exact mul_le_mul_of_nonneg_right (w.latitude_upper (middle a.hm q) a.north
    (a.routes.northOk e.left) (a.routes.northOk e.right) e.link.1 e.u e.blend false)
    (hf.north.range x (actual q)).1

theorem north_upper (hf : f.Ok) :
    northMass c s t u f.north ≤ w.avg (fun v d => due (a.listN v d f)) := by
  refine le_trans ?_ (w.monotone (f:=fun v d => height (a.northCost v d f)) ?_)
  · rw [w.commute height (fun v d => a.northCost v d f)]
    exact height_mono_on (north_bounded hf.north _ _ _ _)
      ((w.limited _ (fun v d _ => a.northCost_limited v d hf)).pre Int.fract)
      fun _ hx hx' => w.north_one hf hx hx'
  · intro v d h
    have k := w.at_corner h
    exact (a.chargeN k.model.sane (inclined k.tilt).1 hf).ge

#print axioms north_upper
end Observation
end N18.Majority

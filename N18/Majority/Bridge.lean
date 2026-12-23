import N18.Majority.Planar

/-! # From grid moments to the true angular features -/
noncomputable section
namespace N18.Majority
open Wheel Mean Real
open Harmonic (phi total total_mul_left total_sum)

variable {α β : Type} {m n : ℕ} [NeZero m] [NeZero n]

def atRay (p : Hat) (x y : ℝ) : Vec := fun j => phi x y j.2 * p.hat j.1
def exactRay (p : Hat) (θ : ℝ) :=
  atRay p (Fence.ax (cos θ)) (Fence.ay (cos θ))

theorem ray_pair (v : Vec) (p : Hat) (x y : ℝ) :
    pairing v (atRay p x y) = localValue v p x y := by
  rw [localValue,Hat.atPoint]
  rw [← show ∑ k, fiber v k x y * p.hat k = _ from p.hat_eval _]
  simp only [pairing,atRay,Fintype.sum_prod_type,fiber,Finset.sum_mul,mul_assoc]

theorem analytic_pair (v : Vec) (p : Hat) (θ : ℝ) :
    pairing v (exactRay p θ) = angular v p θ := ray_pair _ _ _ _

theorem Mean.pair (u : Mean α) (v : Vec) (x : α → Vec) :
    pairing v (fun i => u fun t => x t i) = u fun t => pairing v (x t) := by
  simp only [pairing,u.sum,u.mul]

theorem vertical_pair (ws : List (Window α)) (z : α → ℝ) (t : ℝ) (v : Vec) (x : α → Vec) :
    pairing v (fun i => atHeight ws z t (fun p => x p i)) =
    atHeight ws z t (fun p => pairing v (x p)) := by
  simp only [pairing,atHeight,← total_mul_left]
  rw [total_sum]
  refine Harmonic.total_eq _ fun w _ => ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun _ => mul_left_comm ..

theorem scalar_pair (v x : Vec) (r : ℝ) :
    pairing v (fun i => x i*r) = pairing v x * r := by
  simp only [pairing,Finset.sum_mul,mul_assoc]

theorem grid_pair (v : Vec) (hm : 500 ≤ m) (f : ℝ → ℝ) (p : Hat) :
    pairing v (fun j => onCircle hm f (columnGrid p j)) =
      onCircle hm f (fun i => localValue v p (Wheel.first i) (Wheel.second i)) := by
  unfold onCircle
  change pairing v (fun j => equip _ (fun i : CircleIx m =>
    atRay p (Wheel.first i) (Wheel.second i) j*tube hm i f)) = _
  rw [Mean.pair _ _ (fun i : CircleIx m => fun j =>
    atRay p (Wheel.first i) (Wheel.second i) j*tube hm i f)]
  apply Mean.congr
  intro i
  rw [scalar_pair,ray_pair]

abbrev Raster := ℝ → ℝ → Vec

def draw (ws : List (Window α)) (z : α → ℝ) (p : α → Hat) : Raster :=
  fun x θ j => atHeight ws z x fun k => exactRay (p k) θ j

def restrictTo (r : Raster) (f : Test) : Vec := fun j =>
  height fun x => longitude fun θ => r x θ j * f x θ

theorem restrict_pair (v : Vec) (r : Raster) (f : Test) :
    pairing v (restrictTo r f) =
    height (fun x => longitude fun θ => pairing v (r x θ) * f x θ) := by
  unfold restrictTo
  rw [Mean.pair height _ (fun x j => longitude fun θ => r x θ j*f x θ)]
  apply Mean.congr
  intro x
  rw [Mean.pair longitude _ (fun θ j => r x θ j*f x θ)]
  exact Mean.congr _ fun _ => scalar_pair ..

theorem Planar.bridge {v : Vec} (hv : Planar v) {q : Bool} {f : Test} (hf : Admits q f)
    (hm : 500 ≤ m) (ws : List (Window α)) (z : α → ℝ) (p : α → Hat) :
    pairing v (fun j => height fun x =>
      atHeight ws z x fun k => onCircle hm (f x) (columnGrid (p k) j)) =
    pairing v (restrictTo (draw ws z p) f) := by
  rw [Mean.pair height _ (fun x j =>
    atHeight ws z x fun k => onCircle hm (f x) (columnGrid (p k) j)),restrict_pair]
  apply Mean.congr
  intro x
  rw [vertical_pair ws z x _ (fun k j => onCircle hm (f x) (columnGrid (p k) j))]
  simp only [grid_pair,hv.circle hm _ (hf.periodic x) (hf.range x).limited]
  have d (θ : ℝ) :
      pairing v (draw ws z p x θ) = atHeight ws z x (fun k => angular v (p k) θ) := by
    unfold draw
    rw [vertical_pair _ _ _ _ (fun k => exactRay (p k) θ)]
    simp only [analytic_pair]
  simp only [d,← vertical_mul]
  exact (longitude.vertical ws z x (fun k θ => angular v (p k) θ * f x θ)).symm

#print axioms Planar.bridge
end N18.Majority

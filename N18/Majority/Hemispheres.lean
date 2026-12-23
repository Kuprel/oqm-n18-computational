import N18.Majority.Acceptance

/-!
# Northern coordinates and the two copies of the sphere

The southern copy carries the antipodal point. The two low slots of a
triple occupy the lower two thirds of northern height and its third slot
occupies the upper third.
-/
noncomputable section
namespace N18.Majority
open Real

structure BeamForm where
  x : ℝ
  y : ℝ
  z : ℝ

def BeamForm.val (A : BeamForm) (z θ : ℝ) :=
  A.x * radius z * cos θ + A.y * radius z * sin θ + A.z*z

def BeamForm.length (A : BeamForm) := √(A.x^2 + A.y^2 + A.z^2)
def BeamForm.inner (A B : BeamForm) := A.x*B.x + A.y*B.y + A.z*B.z
def BeamForm.flipped (A : BeamForm) : BeamForm := ⟨A.x,-A.y,A.z⟩

def beamAnswer (B : BeamForm) (z θ : ℝ) : Bool := decide (0 ≤ B.val z θ)

def aliceForm (c s t u : ℝ) (α : Bool) : BeamForm :=
  ⟨oriented (!α) (s*u),0,c+oriented (!α) t⟩

def bobForm (v : Direction) (δ : ℝ) : BeamForm :=
  ⟨v.x*cos δ+v.y*sin δ,-v.x*sin δ+v.y*cos δ,v.z⟩

def wholeNorth (f : Test) : ℝ := height fun z => longitude (f z)

def wholeSouth (f : Test) : ℝ :=
  height fun x => 1/3 * (longitude (f (zLow x)) + longitude (f (zLow x)) +
    longitude (f (zHigh x)))

def marginals (A B : BeamForm) (β : Bool) :=
  wholeNorth (fun z θ => max (A.val z θ) 0 * hit (beamAnswer B z θ) β) +
  wholeSouth (fun z θ => max (-A.val z θ) 0 * hit (!(beamAnswer B z θ)) β)

end N18.Majority

import N18.Harmonic.Sweep

/-!
# Uniform longitude domination for a complete sweep
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory Quadrature Real Finset

namespace Angle

def Applies (m : Bool) (q : List Ray) (n : ℕ) :=
  ∀ f : Test, Supports f → Mirror f → ∀ t : ℝ,
    around (n+n) (step n)
      (fun x => f (cos x/dil m) (if m then cos (2*x)/dil m else 0)) t ≤ onGrid q f

variable {m : Bool} {q : List Ray} {n : ℕ} {f : Test}

theorem zero_pair (h : Supports f) (e : Mirror f) (x u y : ℝ) :
    2 * f 0 0 ≤ f x y + f u (-y) := by
  obtain ⟨a,b,c,hf,l⟩ := h 0 0
  have p := l (-x) y
  have r := l (-u) (-y)
  rw [e] at p r
  linarith only [hf,p,r,l x y,l u (-y)]

theorem center_bound (h : Applies m q n) (hf : Supports f) (he : Mirror f) :
    ((n+n:ℕ):ℝ) * f 0 0 ≤ onGrid q f := by
  have b := add_le_add (h f hf he 0) (h f hf he (π/2))
  rw [around,around,← sum_add_distrib] at b
  have a : ∑ _i ∈ range (n+n), 2*f 0 0 ≤ onGrid q f + onGrid q f := by
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) b
    rw [zero_add, show ∀ x : ℝ, 2*(π/2+x) = 2*x+π by intro;ring,cos_add_pi]
    have en (u : ℝ) : (if m then -u/dil m else (0:ℝ)) = -(if m then u/dil m else 0) := by
      split <;> simp [neg_div]
    rw [en]
    exact zero_pair hf he _ _ _
  rw [sum_const,card_range,nsmul_eq_mul] at a
  linarith only [a]

theorem orbit_bound (h : Applies m q n) (A : Az) (x : E)
    (hf : Supports f) (he : Mirror f) :
    ∑ i ∈ range (n+n), f (A.X m (turn (i*(2*step n)) x))
      (A.V m (turn (i*(2*step n)) x)) ≤ onGrid q f := by
  by_cases hx : lengthMass x*Y x = 0
  · have hz (d : ℝ) : A.X m (turn d x)=0 ∧ A.V m (turn d x)=0 := by
      simp [Az.X,Az.V,Az.wave,Az.sn,Az.cs,turn_Y,length_iso,hx,ax]
    simp only [(fun d => (hz d).1),(fun d => (hz d).2),sum_const,card_range,nsmul_eq_mul]
    exact center_bound h hf he
  obtain ⟨θ,hθ⟩ := A.turn_xy m x hx
  simp only [(fun d => (hθ d).1),(fun d => (hθ d).2)]
  exact h f hf he θ

theorem sym_grid {g : Grid} (hg : Checked m g) (f : Test) :
    onGrid g.lon (sym f) = 2 * onGrid g.lon f := by
  rw [two_mul,← hg.mirror f]
  have h := hg.mirror f
  unfold onGrid sym at *
  rw [total_add,h]

end Angle

def Az.liftTest (A : Az) (m : Bool) (F : ℝ → ℝ → Angle.Test) (x : E) :=
  lengthMass x * F (Z x) (Y x) (A.X m x) (A.V m x)

theorem spin_upper {m : Bool} {g : Grid} {n : ℕ} (hg : Checked m g)
    (h : Angle.Applies m g.lon n) (A : Az) (F : ℝ → ℝ → Angle.Test) (x : E)
    (hf : Angle.Supports (F (Z x) (Y x))) :
    spins (A.liftTest m F) n x ≤ lengthMass x * (2 * Angle.onGrid g.lon (F (Z x) (Y x))) := by
  rw [← Angle.sym_grid hg]
  have e := Angle.orbit_bound h A x (hf.plus hf.flip) (Angle.mirror_sym _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e (length_nonneg x))
  simp only [spins,Az.liftTest,Az.flip_X,Az.flip_V,flip_Z,flip_Y,turn_Z,turn_Y,length_iso,
    Finset.mul_sum,mul_add]

#print axioms spin_upper
end N18.Harmonic

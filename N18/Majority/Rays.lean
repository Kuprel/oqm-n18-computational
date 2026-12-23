import N18.Majority.Receipts

/-! # A signed direction and a rounded longitude give an upper charge -/
noncomputable section
namespace N18.Majority
open Wheel Real Compass
open Quadrature (step)
open Harmonic (quoteAt sg Dir Ray tiltX tiltY demand)
open Fence (dil ax)

theorem Limited.of_fintype {α : Type} [Fintype α] (f : α → ℝ) : Limited f :=
  ⟨∑ i, |f i|,fun i => Finset.single_le_sum (f:=fun j => |f j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)⟩

theorem Mean.finite_mono {α : Type} [Fintype α] (A : Mean α) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : A f ≤ A g :=
  A.mono (Limited.of_fintype _) (Limited.of_fintype _) h

theorem Mean.quote_upper {α : Type} [Fintype α] (A : Mean α) (j : Bool) (c : ℝ)
    {x y : α → ℝ} (h : ∀ i, quoteAt j c (x i) ≤ y i) :
    quoteAt j c (A x) ≤ A y := by
  let z (i : α) := max c |x i|
  have a : c ≤ A z := by
    rw [← A.fixed c]
    exact A.finite_mono fun _ => le_max_left ..
  have b : |A x| ≤ A z := by
    rw [abs_le,neg_le]
    constructor
    · rw [← A.neg]
      exact A.finite_mono fun i => (neg_le_abs (x i)).trans (le_max_right ..)
    · exact A.finite_mono fun i => (le_abs_self (x i)).trans (le_max_right ..)
  refine le_trans ?_ (A.finite_mono h)
  simp only [quoteAt,A.add,A.fixed]
  exact add_le_add_left (max_le a b) _

variable {m : ℕ} [NeZero m] {v : Model} {d : Dir} {b : Band} {rs : List Ray} {s y : ℝ}

def toll (j : Bool) (rs : List Ray) (b : Band) (v : Model) (d : Dir) (i : CircleIx m) :=
  payFor j v d.pt b (raw rs (i+opposite m d.flip))

theorem toll_covers (hs : aligned m rs = true) (hv : v.Sane) (hd : Bounded d.pt)
    (hb : b.Sane) (e : v.arc.lower ≤ s ∧ s ≤ v.arc.upper)
    (r : b.y ≤ y ∧ y ≤ b.Y) (j : Bool) (i : CircleIx m) :
    quoteAt j (v.arc.C*b.Z) (projection s d.T d.B b.Z y (Wheel.first i)) ≤ toll j rs b v d i := by
  have f := ray_checked hs (i+opposite m d.flip)
  have he := at_vertex hv hd hb f.1 f.2.1 e r j
  change quoteAt j _ (projection s (tiltX d.pt) (tiltY d.pt) b.Z y
    (Wheel.first (i+opposite m d.flip))) ≤ _ at he
  rw [first_opposite] at he
  have k := orient_dir d true s b.Z y (Wheel.first i)
  have eq : |projection s (tiltX d.pt) (tiltY d.pt) b.Z y (sg d.flip * Wheel.first i)| =
      |projection s d.T d.B b.Z y (Wheel.first i)| := by
    change |oriented true (projection s (tiltX d.pt) (tiltY d.pt) b.Z y (sg d.flip * Wheel.first i))| = _
    rw [k]
    cases d.negT <;> simp [oriented]
  unfold quoteAt at he
  rw [eq] at he
  exact he

namespace Wheel
variable (hm : 500 ≤ m) (p : CircleIx m × Offset m)

def MatchesAngle (i : Fin 5 → CircleIx m) (θ : ℝ) :=
  roundAt hm p.2 (fun j => Wheel.first (i j)) = ax (cos θ)

theorem middle : MatchesAngle hm p (rounded p) (actual p) := E_first hm p

theorem forward_angle (r : ℕ) :
    MatchesAngle hm p (fun j => rounded p j + (r:CircleIx m)) (actual p + rotation m r) := by
  simp only [MatchesAngle,first,X,angle_add cos_periodic,
    rounded_angle (periodic_add cos_periodic (rotation m r))]
  simp only [actual,add_right_comm (angle p.1) _ (rotation m r)]
  exact roundAt_X hm p.2 (angle p.1+rotation m r)

theorem back_angle (r : ℕ) :
    MatchesAngle hm p (fun j => rounded p j - (r:CircleIx m)) (actual p - rotation m r) := by
  simp only [MatchesAngle,first,X,angle_sub cos_periodic]
  simp only [sub_eq_add_neg,
    rounded_angle (periodic_add cos_periodic (-rotation m r))]
  simp only [actual,add_right_comm (angle p.1) _ (-rotation m r)]
  exact roundAt_X hm p.2 (angle p.1 + -rotation m r)

variable {hm p}
theorem MatchesAngle.estimate {i : Fin 5 → CircleIx m} {θ : ℝ} (a : MatchesAngle hm p i θ)
    (hs : aligned m rs = true) (hv : v.Sane) (hd : Bounded d.pt)
    (hb : b.Sane) (e : v.arc.lower ≤ s ∧ s ≤ v.arc.upper)
    (r : b.y ≤ y ∧ y ≤ b.Y) (j : Bool) :
    quoteAt j (v.arc.C*b.Z) (spin s d.T d.B b.Z y θ) ≤
      roundAt hm p.2 (fun k => toll j rs b v d (i k)) := by
  refine le_trans (le_of_eq ?_) ((roundAt hm p.2).quote_upper j (v.arc.C*b.Z)
    (fun k => toll_covers hs hv hd hb e r j (i k)))
  apply congrArg (quoteAt j (v.arc.C*b.Z))
  unfold MatchesAngle at a
  rw [spin,show (fun k => projection s d.T d.B b.Z y (Wheel.first (i k))) =
    (fun k => d.T*b.Z + s*d.B*y*dil*Wheel.first (i k)) from rfl,
    Mean.add,Mean.fixed,Mean.mul,a,ax]
  unfold dil
  ring

#print axioms MatchesAngle.estimate
end Wheel
end N18.Majority

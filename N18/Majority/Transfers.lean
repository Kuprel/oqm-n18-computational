import N18.Majority.Support
import N18.Majority.Tables

/-! # A common physical upper bound for all the interpolated transfers -/
noncomputable section
namespace N18.Majority
open Harmonic (H U Dir Ray h_pos prob Mix sg)

/-- The bias and the projection at one actual axis. -/
structure Source where
  bias : ℝ
  proj : ℝ

def Source.side (a : Source) (j : Bool) := branch j a.bias a.proj
def Source.total (a : Source) := a.side true + a.side false
def capacity (a b : Source) :=
  (min (a.side true) (b.side true) + min (a.side false) (b.side false))/2

def units (n : ℕ) := (n:ℝ)/H
theorem units_nn (n : ℕ) : 0 ≤ units n := by unfold units;positivity

theorem side_nn (x : Source) (j : Bool) : 0 ≤ x.side j := le_max_right ..

theorem cap_comm (x y : Source) : capacity x y = capacity y x := by
  unfold capacity
  rw [min_comm (x.side true),min_comm (x.side false)]

theorem capacity_ok (x y : Source) (j : Bool) :
    min (x.side j) (y.side j)/2 ≤ capacity x y := by
  have h (s : Bool) := le_min (side_nn x s) (side_nn y s)
  unfold capacity
  cases j <;> linarith only [h true,h false]

def SafeReply (g : Spec) (d : Dir) (a : Reply) (x : Source) :=
  marginTicks g < a.cost.toNat →
    units a.cost.toNat - prob g.eps ≤ x.side (a.plus != d.negT)

theorem covers {g : Spec} {b : Budget} {c s t u z y θ : ℝ}
    {p : Band} {v : Model} {d : Dir} {r : Ray}
    (a : Setting g b c s t u v d) (h : Nearby b z y p) (w : BeamPoint b θ d r) :
    SafeReply g d (reply (light v d.pt p) r) ⟨c*z,spin s t u z y θ⟩ := by
  intro k
  exact (safe_branch a h w k).trans (le_max_left ..)

theorem limit_bounds (e : ℕ) (a b : Reply) (z : Word) :
    2*limitMove e a b z ≤ a.cost.toNat ∧ 2*limitMove e a b z ≤ b.cost.toNat := by
  unfold limitMove
  split <;> omega

theorem within_capacity {g : Spec} {d : Dir} {a b : Reply} {x y : Source}
    (ha : SafeReply g d a x) (hb : SafeReply g d b y) (z : Word) :
    units (limitMove (marginTicks g) a b z) ≤ capacity x y := by
  unfold limitMove
  split
  next e =>
    let k := min z.toNat ((min a.cost.toNat b.cost.toNat - marginTicks g)/2)
    change units k ≤ _
    refine le_trans ?_ (capacity_ok x y (a.plus != d.negT))
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply le_min
    · by_cases h : k = 0
      · simpa [h,units] using side_nn x (a.plus != d.negT)
      have t : 2*k + marginTicks g ≤ a.cost.toNat := by unfold k at *;omega
      have u := ha (by omega)
      rw [← margin_cost] at u
      have l : units (2*k+marginTicks g) ≤ units a.cost.toNat :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr t) h_pos.le
      have v : units (2*k+marginTicks g) = 2*units k+(marginTicks g:ℝ)/H := by
        unfold units
        push_cast
        ring
      linarith only [u,l,v]
    · rw [e]
      by_cases h : k = 0
      · simpa [h,units] using side_nn y (b.plus != d.negT)
      have t : 2*k + marginTicks g ≤ b.cost.toNat := by unfold k at *;omega
      have u := hb (by omega)
      rw [← margin_cost] at u
      have l : units (2*k+marginTicks g) ≤ units b.cost.toNat :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr t) h_pos.le
      have v : units (2*k+marginTicks g) = 2*units k+(marginTicks g:ℝ)/H := by
        unfold units
        push_cast
        ring
      linarith only [u,l,v]
  next =>
    apply le_trans _ (capacity_ok x y true)
    simpa [units] using div_nonneg (le_min (side_nn x true) (side_nn y true))
      (by norm_num : (0:ℝ) ≤ 2)

structure FitsTrace (a b c : Reply) (r : Trace) : Prop where
  first : r.a+r.j+r.k = a.cost.toNat
  second : r.b+r.k+r.i = b.cost.toNat
  third : r.c+r.i+r.j = c.cost.toNat

structure FitsSources (x y z : Source) (r : Trace) : Prop where
  i : units r.i ≤ capacity y z
  j : units r.j ≤ capacity z x
  k : units r.k ≤ capacity x y

theorem move_ok (m : Model) (c : Caps) (e : ℕ) (a b d : Reply) :
    FitsTrace a b d (moveAt m c e a b d) := by
  let v := suggest m c e.toUInt64 a b d
  have h := limit_bounds e b d v.i
  have k := limit_bounds e d a v.j
  have l := limit_bounds e a b v.k
  unfold v at *
  constructor <;> simp only [moveAt] <;> omega

theorem safe_move {g : Spec} {d : Dir} {a b f : Reply} {x y z : Source}
    (ha : SafeReply g d a x) (hb : SafeReply g d b y) (hf : SafeReply g d f z)
    (m : Model) (c : Caps) : FitsSources x y z (moveAt m c (marginTicks g) a b f) :=
  ⟨within_capacity hb hf _,within_capacity hf ha _,within_capacity ha hb _⟩

theorem FitsTrace.reflect {a b c : Reply} {r : Trace} (h : FitsTrace a b c r) :
    FitsTrace b a c r.mirror := by
  obtain ⟨a,b,c⟩ := h
  constructor <;> simp only [Trace.mirror] <;> omega

theorem FitsSources.reflect {x y z : Source} {r : Trace} (h : FitsSources x y z r) :
    FitsSources y x z r.mirror := by
  constructor
  · rw [cap_comm];exact h.j
  · rw [cap_comm];exact h.i
  · rw [cap_comm];exact h.k

#print axioms safe_move
end N18.Majority

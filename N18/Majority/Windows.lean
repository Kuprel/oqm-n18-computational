import N18.Majority.Ramp
import N18.Harmonic.Blend

/-! # The contribution of a mesh point to both adjacent intervals -/
noncomputable section
namespace N18.Majority
open Harmonic (Mix total)

variable {α : Type}

structure Window (α : Type) where
  left : ℝ
  point : α
  right : ℝ

def windows (z : α → ℝ) (l : ℝ) : List α → List (Window α)
  | [] => []
  | [p] => [⟨l,p,z p⟩]
  | p::q::ps => ⟨l,p,z q⟩ :: windows z (z p) (q::ps)

def Window.coefficient (w : Window α) (z : α → ℝ) (x : ℝ) :=
  rising w.left (z w.point) x + falling (z w.point) w.right x

structure Window.Ok (w : Window α) (z : α → ℝ) : Prop where
  first : 0 ≤ w.left
  left : w.left ≤ z w.point
  right : z w.point ≤ w.right
  last : w.right ≤ 1

variable {z : α → ℝ} {w : Window α} {l x : ℝ}

theorem Window.Ok.mass (h : w.Ok z) :
    height (w.coefficient z) = (w.right-w.left)/2 := by
  change height (fun x => rising _ _ x + falling _ _ x) = _
  rw [height.add,rising_mass h.first h.left (h.right.trans h.last),
    falling_mass (h.first.trans h.left) h.right h.last]
  ring

theorem Window.Ok.pos (h : w.Ok z) (x : ℝ) : 0 ≤ w.coefficient z x :=
  add_nonneg (ramp_bounds h.left x).2.1 (ramp_bounds h.right x).1

theorem Window.Ok.bound (h : w.Ok z) (x : ℝ) : w.coefficient z x ≤ 2 := by
  have ⟨a,b,c⟩ := ramp_bounds h.left x
  have ⟨d,e,f⟩ := ramp_bounds h.right x
  unfold Window.coefficient
  linarith only [a,c,e,f,(cell_unit h.left x).2,(cell_unit h.right x).2]

theorem windows_points (z : α → ℝ) (l : ℝ) (xs : List α) :
    (windows z l xs).map Window.point = xs := by
  induction xs generalizing l with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q ps => rw [windows,List.map_cons,ih]

def Trail (z : α → ℝ) (R : α → α → Prop) (p : α) : List α → Prop
  | [] => z p = 1
  | q::ps => z p ≤ z q ∧ (z p < z q → R p q) ∧ Trail z R q ps

def Covering (z : α → ℝ) (R : α → α → Prop) (xs : List α) :=
  ∃ p ps, xs = p::ps ∧ z p = 0 ∧ Trail z R p ps

variable {p q : α} {ps : List α} {R : α → α → Prop}

theorem Trail.upper (h : Trail z R p ps) : z p ≤ 1 := by
  induction ps generalizing p with
  | nil => exact Eq.le h
  | cons q ps ih =>
    rw [Trail] at h
    exact h.1.trans (ih h.2.2)

theorem Trail.window (h : Trail z R p ps) (hl : 0 ≤ l) (hk : l ≤ z p)
    (hw : w ∈ windows z l (p::ps)) : w.Ok z := by
  induction ps generalizing l p with
  | nil =>
    simp only [windows,List.mem_singleton] at hw
    subst w
    exact ⟨hl,hk,le_rfl,h.upper⟩
  | cons q ps ih =>
    rw [Trail] at h
    rw [windows,List.mem_cons] at hw
    rcases hw with rfl|hw
    · exact ⟨hl,hk,h.1,h.2.2.upper⟩
    · exact ih h.2.2 (hl.trans hk) h.1 hw

def atHeight (ws : List (Window α)) (z : α → ℝ) (x : ℝ) (f : α → ℝ) :=
  total ws fun w => w.coefficient z x * f w.point

theorem zero_cell_before {a b : ℝ} (e : x < a) (k : a ≤ b) : cell a b x = 0 := by
  rw [cell_eq k,if_neg (fun h => (not_lt.mpr h.1) e)]

theorem zero_cell_after {a b : ℝ} (e : b ≤ x) (k : a ≤ b) : cell a b x = 0 := by
  rw [cell_eq k,if_neg (fun h => (not_le.mpr h.2) e)]

theorem Trail.early (h : Trail z R p ps) (hx : x < z p) (f : α → ℝ) (l : ℝ) :
    atHeight (windows z l (p::ps)) z x f = rising l (z p) x*f p := by
  induction ps generalizing l p with
  | nil =>
    simp only [windows,atHeight,Harmonic.total_cons,Harmonic.total_nil,
      Window.coefficient,falling,zero_cell_before hx le_rfl,mul_zero,zero_div,add_zero]
  | cons q ps ih =>
    rw [Trail] at h
    rw [windows,atHeight,Harmonic.total_cons]
    have k := ih h.2.2 (hx.trans_le h.1) (z p)
    unfold atHeight at k
    rw [k]
    simp only [Window.coefficient,falling,rising,zero_cell_before hx h.1,
      mul_zero,zero_div,zero_mul,add_zero]

#print axioms Trail.early
end N18.Majority

import N18.Majority.Large
/-!
# Rounding the coefficients of a price

Each latitude interpolation rounds three coefficients down. Three
extra ticks pay for these floors. A further term covers the discrepancy
between the exact and the stored angular coordinates.
-/
noncomputable section
namespace N18.Majority
open Harmonic (H U M h_pos u_pos sg phi sum_four SignPair Ray unitCoord)

theorem divide_int (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((a / (b:ℤ) : ℤ) : ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a / (b:ℤ) : ℤ) : ℝ) + 1 := by
  have h : 0 < (b:ℤ) := by exact_mod_cast hb
  have h' : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ h',div_le_iff₀ h']
  have eq := Int.emod_add_mul_ediv a b
  have hp := Int.emod_nonneg a h.ne'
  have hq := Int.emod_lt_of_pos a h
  have hl : a / b * (b:ℤ) ≤ a := by rw [mul_comm];omega
  have hu : a ≤ (a / b + 1) * (b:ℤ) := by rw [add_mul,one_mul,mul_comm];omega
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem up_int (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ up a b ∧ (up a b:ℝ) ≤ (a:ℝ)/b + 1 := by
  have h := divide_int (-a) hb
  simp only [up,Int.cast_neg,neg_div] at *
  constructor <;> linarith only [h.1,h.2]

def plane (p : Coeff) (x y : ℝ) : ℝ := p.a + p.b*x + p.c*y

theorem plane_val (p : Coeff) (q : Ray) :
    plane p q.X q.Y = (p.val q:ℝ)/U := by
  unfold plane Ray.X Ray.Y unitCoord Coeff.val
  push_cast
  rw [Harmonic.u_val]
  ring

theorem abs_error {x y a b t : ℝ} (h : |a-b| ≤ t) (hx : |x| ≤ 1)
    (hy : y = b*x) : a*x ≤ y + t := by
  subst y
  have w := mul_le_mul_of_nonneg_left hx (abs_nonneg (a-b))
  rw [mul_one,← abs_mul] at w
  linarith only [(le_abs_self _).trans (w.trans h)]

theorem err_mul {x a b : ℝ} (h : |a-b| ≤ 1) (hx : |x| ≤ 1) :
    a*x ≤ b*x+1 := abs_error h hx rfl

theorem err_ray (a : ℤ) {x y : ℝ} (h : |x-y| ≤ 1/U) :
    a*x ≤ a*y + (a.natAbs:ℝ)/U := by
  have t := (le_abs_self ((a:ℝ)*(x-y))).trans ((abs_mul ..).le.trans
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  have e : (a.natAbs:ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [e]
  rw [← mul_div_assoc,mul_one] at t
  linarith only [t]

theorem affine_error {x y A B C z : ℝ} {p : Coeff} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hA : A+2 ≤ (p.a:ℝ)+z) (hB : |B-p.b| ≤ 1) (hC : |C-p.c| ≤ 1) :
    A + B*x + C*y ≤ plane p x y+z := by
  unfold plane
  linarith only [hA,err_mul hB hx,err_mul hC hy]

def Hat.atPoint (z : Hat) (f : Pos → ℝ) := f z.j.castSucc * z.u + f z.j.succ * z.v

def Hat.step (z : Hat) (x y : ℤ) := (x*z.l+y*z.r)/(z.span:ℤ)

theorem Hat.step_bounds {z : Hat} (hz : 0 < z.span) (f : Pos → ℤ) :
    let n := z.step (f z.j.castSucc) (f z.j.succ)
    (n:ℝ) ≤ z.atPoint (fun k => f k) ∧ z.atPoint (fun k => f k) ≤ (n:ℝ)+1 := by
  have e := divide_int (f z.j.castSucc * z.l + f z.j.succ * z.r) hz
  have h : ((f z.j.castSucc * z.l + f z.j.succ * z.r:ℤ):ℝ)/z.span =
      z.atPoint (fun k => f k) := by
    unfold atPoint u v
    push_cast
    ring
  rw [h] at e
  exact e

theorem interp_upper {z : Hat} (hz : 0 < z.span) (f : Quote) {q : Pick} (h : q.Ok) :
    z.atPoint (fun j => plane (f j) q.x q.y) ≤
      ((interp z f).val q.raw.node.ray:ℝ)/U := by
  let b := z.step (f z.j.castSucc).b (f z.j.succ).b
  let c := z.step (f z.j.castSucc).c (f z.j.succ).c
  have h₁ := Hat.step_bounds hz (fun i => (f i).a)
  have h₂ := Hat.step_bounds hz (fun i => (f i).b)
  have h₃ := Hat.step_bounds hz (fun i => (f i).c)
  have hb : |z.atPoint (fun j => (f j).b) - (b:ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by dsimp [b];linarith only [h₂.1],by dsimp [b];linarith only [h₂.2]⟩
  have hc : |z.atPoint (fun j => (f j).c) - (c:ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by dsimp [c];linarith only [h₃.1],by dsimp [c];linarith only [h₃.2]⟩
  have e₁ := (err_mul hb h.xle).trans (add_le_add (err_ray b h.dx) le_rfl)
  have e₂ := (err_mul hc h.yle).trans (add_le_add (err_ray c h.dy) le_rfl)
  have v := (up_int ((b.natAbs:ℤ)+c.natAbs) (by decide : 0 < U)).1
  rw [Int.cast_add,Int.cast_natCast,Int.cast_natCast,add_div] at v
  rw [← plane_val]
  let a := z.step (f z.j.castSucc).a (f z.j.succ).a
  change _ ≤ plane ⟨a+3+up ((b.natAbs:ℤ)+c.natAbs) U,b,c⟩ _ _
  have w : z.atPoint (fun j => (f j).a) ≤ (a:ℝ)+1 := h₁.2
  simp only [Hat.atPoint,plane,Int.cast_add,Int.cast_ofNat] at w e₁ e₂ ⊢
  linarith only [w,e₁,e₂,v]

end N18.Majority

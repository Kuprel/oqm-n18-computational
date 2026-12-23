import N18.Harmonic.FourNodes
import N18.Harmonic.Features

/-!
# Removing the affine part of a convex test

Only functions with an affine minorant touching at every point are
needed. Subtracting a fitted affine function makes the cost and both
first moments vanish. This leaves a uniform allowance for interpolation
and rounding near the center.
-/

noncomputable section
namespace N18.Harmonic.Angle
open Real

abbrev Test := ℝ → ℝ → ℝ

def Supports (f : Test) : Prop :=
  ∀ x y : ℝ, ∃ a b c : ℝ, f x y = a+b*x+c*y ∧ ∀ u v : ℝ, a+b*u+c*v ≤ f u v

def Mirror (f : Test) : Prop := ∀ x y, f (-x) y = f x y

def Guarded (f : Test) : Prop :=
  ∀ a b c : ℝ, (∀ u v, a+b*u+c*v ≤ f u v) → |b| ≤ -3*a ∧ |c| ≤ -3*a

def onGrid (q : List Ray) (f : Test) := total q fun r => f r.X r.Y

structure Centered (q : List Ray) : Prop where
  pos : 0 < q.length
  valid : ∀ r ∈ q, r.Valid
  mirror : ∀ f : Test, onGrid q (fun x y => f (-x) y) = onGrid q f
  mean : total q Ray.Y = 0
  xx : (q.length:ℝ) ≤ 3 * total q (fun r => r.X*r.X)
  yy : (q.length:ℝ) ≤ 3 * total q (fun r => r.Y*r.Y)

def Orthogonal (q : List Ray) (f : Test) :=
  onGrid q f = 0 ∧ total q (fun r => r.X*f r.X r.Y) = 0 ∧
    total q (fun r => r.Y*f r.X r.Y) = 0

variable {q : List Ray} {f : Test}

theorem odd_zero (h : Centered q) (he : Mirror f) :
    total q (fun r => r.X*f r.X r.Y) = 0 := by
  unfold Mirror at he
  have a := h.mirror (fun x y => x*f x y)
  simp only [onGrid,he,show ∀ r : Ray, -r.X*f r.X r.Y = (-1)*(r.X*f r.X r.Y) by intros;ring,
    total_mul_left] at a
  linarith only [a]

theorem x_zero (h : Centered q) : total q Ray.X = 0 := by
  simpa only [mul_one] using odd_zero (f:=fun _ _ => 1) h (fun _ _ => rfl)

theorem xy_zero (h : Centered q) : total q (fun r => r.X*r.Y) = 0 :=
  odd_zero (f:=fun _ y => y) h (fun _ _ => rfl)

theorem ortho {q : List Ray} (h : Centered q) (hf : Supports f) (he : Mirror f) :
    ∃ a c : ℝ, onGrid q f = q.length * a ∧
      let g : Test := fun x y => f x y + (-a) + (-c)*y
      Supports g ∧ Mirror g ∧ Orthogonal q g := by
  have h₁ : 0 < (q.length:ℝ) := by exact_mod_cast h.pos
  have h₂ : 0 < total q (fun r => r.Y*r.Y) := by linarith only [h₁,h.yy]
  let a := onGrid q f/(q.length:ℝ)
  let c := total q (fun r => r.Y*f r.X r.Y) / total q (fun r => r.Y*r.Y)
  let g : Test := fun x y => f x y + (-a) + (-c)*y
  have ha : onGrid q f = q.length*a := by rw [mul_div_cancel₀ _ h₁.ne']
  have hc : total q (fun r => r.Y*f r.X r.Y) = c * total q (fun r => r.Y*r.Y) :=
    (div_mul_cancel₀ _ h₂.ne').symm
  have hg : Mirror g := by intros x y; dsimp only [g];rw [he]
  refine ⟨a,c,ha,?_,hg,?_,odd_zero h hg,?_⟩
  · intro x y
    obtain ⟨p,b,d,r,t⟩ := hf x y
    refine ⟨p-a,b,d-c,?_,fun u v => ?_⟩
    · simp only [r];ring
    · dsimp only [g]
      linarith only [t u v]
  · unfold onGrid at *
    simp only [total_add,total_const,total_mul_left,h.mean]
    linarith only [ha]
  · change total q (fun r => r.Y*(f r.X r.Y + -a + -c*r.Y)) = 0
    simp only [mul_add, mul_left_comm (Ray.Y _) (-c),total_add,total_mul_left,
      total_mul,h.mean]
    linarith only [hc]

theorem coord_range {n : ℕ} (h : n ≤ 2*U) : |unitCoord n| ≤ 1 := by
  have hr : (n:ℝ) ≤ 2*U := by exact_mod_cast h
  rw [unitCoord,abs_div,abs_of_pos u_pos,div_le_iff₀ u_pos,one_mul,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem guarded_one {p w : Ray → ℝ} {a b c : ℝ} (h : Centered q)
    (hf : onGrid q f = 0) (hp : total q p = 0) (hw : total q w = 0)
    (hpw : total q (fun r => p r * w r) = 0)
    (hpp : (q.length:ℝ) ≤ 3 * total q (fun r => p r * p r))
    (hpf : total q (fun r => p r * f r.X r.Y) = 0)
    (hv : ∀ r ∈ q, |p r| ≤ 1)
    (hl : ∀ r ∈ q, a + b * p r + c * w r ≤ f r.X r.Y) : |b| ≤ -3*a := by
  unfold onGrid at hf
  have hq : 0 < (q.length:ℝ) := by exact_mod_cast h.pos
  have he (s : ℝ) (hs : |s| ≤ 1) : q.length*a + s*b*total q (fun r => p r*p r) ≤ 0 := by
    have h₀ (r : Ray) (hr : r ∈ q) :
        a + b*p r + c*w r + (s*a)*p r + (s*b)*(p r*p r) + (s*c)*(p r*w r) ≤
          f r.X r.Y + s*(p r*f r.X r.Y) := by
      have ha : |s*p r| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ hs (abs_nonneg _) (hv r hr)
      have hb : 0 ≤ 1+s*p r := by linarith only [(abs_le.mp ha).1]
      linarith only [mul_le_mul_of_nonneg_left (hl r hr) hb]
    have r := total_mono q h₀
    simp only [total_add,total_mul_left,total_const,hp,hw,hpw,hpf,hf] at r
    linarith only [r]
  have hb : (q.length:ℝ)*a+|b| * total q (fun r => p r*p r) ≤ 0 := by
    rcases le_total 0 b with h|h
    · simpa only [abs_of_nonneg h,one_mul] using he 1 (by norm_num)
    · simpa only [abs_of_nonpos h,neg_one_mul] using he (-1) (by norm_num)
  apply le_of_mul_le_mul_left _ hq
  linarith only [hb,mul_le_mul_of_nonneg_left hpp (abs_nonneg b)]

theorem guarded (h : Centered q) (hf : Orthogonal q f) : Guarded f := by
  intro a b c hl
  refine ⟨guarded_one (a:=a) (b:=b) (c:=c) h hf.1 (x_zero h) h.mean (xy_zero h) h.xx hf.2.1
    (fun _ hr => coord_range (h.valid _ hr).1) (fun r _ => hl r.X r.Y),?_⟩
  have e : total q (fun r => r.Y*r.X) = 0 := by simp only [mul_comm (Ray.Y _),xy_zero h]
  exact guarded_one (a:=a) (b:=c) (c:=b) h hf.1 h.mean (x_zero h) e h.yy hf.2.2
    (fun _ hr => coord_range (h.valid _ hr).2) (fun r _ => by linarith only [hl r.X r.Y])

end N18.Harmonic.Angle

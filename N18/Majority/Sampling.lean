import N18.Majority.Section
import N18.Harmonic.Fund

/-! # Conditioning on a vertical mesh point -/
noncomputable section
namespace N18.Majority
open Harmonic (total Mix)
variable {α β : Type}

theorem Mean.list (m : Mean α) (ps : List β) (f : β → α → ℝ) :
    m (fun x => total ps fun p => f p x) = total ps fun p => m (f p) := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [Harmonic.total_cons,m.add,ih]

theorem Mean.avg (m : Mean α) (u : Mix) (f g : α → ℝ) :
    m (fun x => u.avg (f x) (g x)) = u.avg (m f) (m g) := by
  simp only [Mix.avg,m.add,m.mul]

theorem Limited.list (ps : List β) (f : β → α → ℝ) (h : ∀ p ∈ ps, Limited (f p)) :
    Limited (fun x => total ps fun p => f p x) := by
  induction ps with
  | nil => simpa using (Limited.const (α:=α) 0)
  | cons p ps ih =>
    simp only [Harmonic.total_cons]
    exact (h p (by simp)).add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

def UnitRange (f : α → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1
theorem UnitRange.limited {f : α → ℝ} (h : UnitRange f) : Limited f := Limited.range h

theorem Mean.unit (m : Mean α) {f : α → ℝ} (h : UnitRange f) : 0 ≤ m f ∧ m f ≤ 1 :=
  ⟨m.pos f h.limited fun x => (h x).1,
    (m.mono h.limited (Limited.const 1) fun x => (h x).2).trans_eq (m.fixed 1)⟩

theorem height_mono {f g : ℝ → ℝ} (hf : Limited f) (hg : Limited g)
    (h : ∀ x, 0 ≤ x → x < 1 → f x ≤ g x) : height f ≤ height g :=
  longitude.mono (hf.pre Int.fract) (hg.pre Int.fract) fun x =>
    h _ (Int.fract_nonneg x) (Int.fract_lt_one x)

variable {w : Window α} {z : α → ℝ} {R : α → α → Prop} {xs : List α}

def Window.area (w : Window α) := (w.right-w.left)/2
theorem Window.Ok.limited (h : w.Ok z) : Limited (w.coefficient z) :=
  Limited.range fun x => ⟨h.pos x,h.bound x⟩

def Window.pick (w : Window α) (z : α → ℝ) (f : ℝ → ℝ) :=
  height (fun x => w.coefficient z x * f x) / w.area

theorem Window.Ok.sandwich (h : w.Ok z) {f : ℝ → ℝ} (k : UnitRange f) :
    0 ≤ height (fun x => w.coefficient z x * f x) ∧
    height (fun x => w.coefficient z x * f x) ≤ w.area :=
  ⟨height.pos _ (h.limited.mul k.limited) fun x => mul_nonneg (h.pos x) (k x).1,
   (height.mono (h.limited.mul k.limited) h.limited fun x =>
      mul_le_of_le_one_right (h.pos x) (k x).2).trans_eq h.mass⟩

theorem Window.Ok.bounds (h : w.Ok z) {f : ℝ → ℝ} (k : UnitRange f) :
    0 ≤ w.pick z f ∧ w.pick z f ≤ 1 ∧
    w.pick z f * w.area = height (fun x => w.coefficient z x * f x) := by
  have ⟨a,b⟩ := h.sandwich k
  have e := a.trans b
  unfold Window.pick
  rcases e.eq_or_lt with e|e
  · rw [← e] at b ⊢
    rw [le_antisymm b a]
    simp
  exact ⟨div_nonneg a e.le,(div_le_one e).mpr b,div_mul_cancel₀ _ e.ne'⟩

theorem Covering.integrate (h : Covering z R xs) (f : α → ℝ) :
    height (fun x => atHeight (windows z 0 xs) z x f) =
      total (windows z 0 xs) (fun w => w.area*f w.point) := by
  unfold atHeight
  rw [height.list]
  refine Harmonic.total_eq _ ?_
  intro w hw
  rw [height.right,(h.window hw).mass]
  rfl

theorem Covering.fold (h : Covering z R xs) {f : ℝ → ℝ} (k : UnitRange f) (c : α → ℝ) :
    height (fun x => atHeight (windows z 0 xs) z x c * f x) =
      total (windows z 0 xs) (fun w => w.pick z f * w.area * c w.point) := by
  unfold atHeight
  simp only [← Harmonic.total_mul]
  rw [height.list]
  refine Harmonic.total_eq _ ?_
  intro w hw
  rw [((h.window hw).bounds k).2.2,← height.right]
  exact height.congr fun x => mul_right_comm _ _ _

#print axioms Covering.fold
end N18.Majority

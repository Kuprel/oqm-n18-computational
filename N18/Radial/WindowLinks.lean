import N18.Radial.WindowArc

namespace N18.Interpolation.LabelLaw.Ball
open Real Set
noncomputable section

namespace Mesh

abbrev Test := ℕ → ℕ → ℕ → Bool

def Sound (test : Test) (f : ℕ → ℝ) : Prop :=
  ∀ {a b d}, test a b d = true → f a ≤ f b ∧ f b - f a ≤ rad d

def step : Test := fun a b d => decide (a ≤ b ∧ b ≤ a+d)

theorem step_spec : Sound step rad := by
  intro a b d hc
  obtain ⟨h,k⟩ := of_decide_eq_true hc
  have x := (Nat.cast_le (α := ℝ)).mpr h
  have y := (Nat.cast_le (α := ℝ)).mpr k
  rw [Nat.cast_add] at y
  unfold rad
  constructor <;> linarith

def links (test : Test) (b d a : ℕ) : List ℕ → Bool
  | [] => test a b d
  | x::xs => test a x (2*d) && links test b d x xs

def check (test : Test) (a b d : ℕ) : List ℕ → Bool
  | [] => false
  | x::xs => test a x d && links test b d x xs

variable {test : Test} {f : ℕ → ℝ} (hs : Sound test f)
variable {a b d : ℕ} {xs : List ℕ} {t : ℝ}

include hs

theorem links_spec (hc : links test b d a xs = true)
    (ha : f a - rad d ≤ t) (hb : t ≤ f b) :
    ∃ x ∈ a::xs, |t-f x| ≤ rad d := by
  induction xs generalizing a with
  | nil =>
    have hk := (hs hc).2
    exact ⟨a,List.mem_cons_self,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  | cons x xs ih =>
    rw [links,Bool.and_eq_true] at hc
    by_cases e : t ≤ f a + rad d
    · exact ⟨a,List.mem_cons_self,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    have h2 := (hs hc.1).2
    rw [show rad (2*d) = 2*rad d by unfold rad; push_cast; ring] at h2
    obtain ⟨p,m,h⟩ := ih hc.2 (by linarith)
    exact ⟨p,List.mem_cons_of_mem _ m,h⟩

theorem check_spec (hc : check test a b d xs = true) (ht : t ∈ Icc (f a) (f b)) :
    ∃ x ∈ xs, |t-f x| ≤ rad d := by
  cases xs with
  | nil => simp [check] at hc
  | cons x xs =>
    rw [check,Bool.and_eq_true] at hc
    exact links_spec (test := test) (f := f) (d := d) (a := x) (b := b) (xs := xs) @hs hc.2 (by linarith [(hs hc.1).2,ht.1]) ht.2

end Mesh
end
end N18.Interpolation.LabelLaw.Ball

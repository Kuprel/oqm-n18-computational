import N18.Majority.Ceilings

/-! # Boundedness on the part of the space where order is used -/
noncomputable section
namespace N18.Majority
open Wheel Real
open Harmonic (Mix quoteAt sg Dir)
variable {α β : Type} {f g : α → ℝ}

theorem Limited.sandwich (hg : Limited g) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ g x) : Limited f := by
  obtain ⟨C,k⟩ := hg
  refine ⟨C,fun x => ?_⟩
  rw [abs_of_nonneg (hf x)]
  exact (h x).trans ((le_abs_self _).trans (k x))

theorem Limited.avg (u : Mix) (hf : Limited f) (hg : Limited g) :
    Limited fun x => u.avg (f x) (g x) :=
  ((Limited.const u.a).mul hf).add ((Limited.const u.b).mul hg)

theorem Limited.of_finite_choice [Fintype β] (b : α → β) (k : β → ℝ) :
    Limited fun x => k (b x) := (Limited.of_fintype k).pre b

theorem Limited.expect (A : α → Mean β) (w : α → β → ℝ)
    (h : Limited (fun p : α × β => w p.1 p.2)) :
    Limited (fun x => A x (w x)) := Mean.limited A h

theorem Limited.absolute (h : Limited f) : Limited (fun x => |f x|) := by
  obtain ⟨C,k⟩ := h
  exact ⟨C,fun x => by rw [abs_abs];exact k x⟩

theorem Limited.maximum (a : Limited f) (b : Limited g) : Limited fun x => max (f x) (g x) := by
  obtain ⟨s,h⟩ := a
  obtain ⟨t,k⟩ := b
  refine ⟨max s t,fun x => ?_⟩
  dsimp only
  rcases le_total (f x) (g x) with e|e
  · rw [max_eq_right e];exact (k x).trans (le_max_right ..)
  · rw [max_eq_left e];exact (h x).trans (le_max_left ..)

theorem Limited.quote (j : Bool) (a : Limited f) (b : Limited g) :
    Limited fun x => quoteAt j (f x) (g x) :=
  (a.maximum b.absolute).add ((Limited.const _).mul a)

theorem Limited.cosine (f : α → ℝ) : Limited fun x => cos (f x) :=
  ⟨1,fun _ => abs_cos_le_one _⟩

theorem Limited.latitude_at (j : Bool) (c s t u : ℝ) (z θ : α → ℝ)
    (hz : Limited z) (hy : Limited fun x => radius (z x)) :
    Limited (fun x => latitude j c s t u (z x) (θ x)) :=
  Limited.quote j ((Limited.const _).mul hz)
    (((Limited.const _).mul hz).add (((Limited.const _).mul hy).mul (Limited.cosine θ)))

theorem Limited.lat_angle (j : Bool) (c s t u z : ℝ) : Limited (latitude j c s t u z) :=
  Limited.latitude_at j c s t u (fun _ => z) (fun x => x) (Limited.const _) (Limited.const _)

theorem radius_le (x : ℝ) : radius x ≤ 1 := by
  rw [radius,sqrt_le_iff]
  exact ⟨zero_le_one,by nlinarith⟩

theorem Limited.rad (f : α → ℝ) : Limited (fun x => radius (f x)) :=
  Limited.range fun _ => ⟨radius_pos _,radius_le _⟩

theorem height_mono_on {f g : ℝ → ℝ}
    (hf : Limited fun x => f (Int.fract x)) (hg : Limited fun x => g (Int.fract x))
    (h : ∀ x, 0 ≤ x → x < 1 → f x ≤ g x) : height f ≤ height g :=
  longitude.mono hf hg fun x => h _ (Int.fract_nonneg x) (Int.fract_lt_one x)

theorem Limited.frac : Limited (Int.fract : ℝ → ℝ) :=
  Limited.range fun x => ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩

variable {m n : ℕ} {a : Design m n} {c s t u : ℝ} {o : Corridor a c s} (w : Observation o t u)

theorem Observation.limited (F : Vertex → Dir → α → ℝ)
    (h : ∀ v d, w.corner v d → Limited (F v d)) :
    Limited (fun x => w.avg fun v d => F v d x) :=
  Limited.avg _ (Limited.avg _ (h _ _ ⟨.inl rfl,.inl rfl⟩) (h _ _ ⟨.inl rfl,.inr rfl⟩))
    (Limited.avg _ (h _ _ ⟨.inr rfl,.inl rfl⟩) (h _ _ ⟨.inr rfl,.inr rfl⟩))

#print axioms Limited.latitude_at
#print axioms Observation.limited
end N18.Majority

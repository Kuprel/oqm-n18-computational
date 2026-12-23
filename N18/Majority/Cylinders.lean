import N18.Majority.Waves

/-! # Separating the longitude and height factors of the two meshes -/
noncomputable section
namespace N18.Majority
open Real

abbrev ProfileAt := ℝ → Pos → ℝ

def display (L : ProfileAt) : Raster := fun x θ j => wave θ j.2 * L x j.1

def ProfileOk (L : ProfileAt) :=
  (∀ x i, 0 ≤ L x i) ∧ ∀ i, Limited fun x => L x i

variable {α β : Type} {ps : List α} {R : α → α → Prop} {z : α → ℝ}
  {L M : ProfileAt} {g : Spec} {b : Budget}

def verticalHat (ws : List (Window α)) (z : α → ℝ) (p : α → Hat) : ProfileAt :=
  fun x i => atHeight ws z x fun k => (p k).hat i

theorem draw_as_display (ws : List (Window α)) (z : α → ℝ) (p : α → Hat) :
    draw ws z p = display (verticalHat ws z p) := by
  funext x θ j
  simp only [draw,display,verticalHat,exactRay,atRay,wave,atHeight,
    mul_left_comm _ (Harmonic.phi _ _ _),Harmonic.total_mul_left]

theorem vertical_ok (h : Covering z R ps) (p : α → Hat) :
    ProfileOk (verticalHat (windows z 0 ps) z p) := by
  constructor
  · intro x i
    have e := h.mono x (f:=fun _ => 0) (g:=fun k => (p k).hat i) (fun _ _ => Hat.hat_nn ..)
    simpa only [verticalHat,atHeight,mul_zero,Harmonic.total_const] using e
  · intro i
    exact h.limited (fun k _ => (p k).hat i) fun _ _ => Limited.const _

def postsN (g : Spec) := verticalHat (windowsN g) northY North.h
def postsF (g : Spec) (k : Family) :=
  verticalHat (windowsF g) tripleY (fun p => k.hat p)

theorem north_view (g : Spec) : northRaster g = display (postsN g) := draw_as_display ..
theorem partner_view (g : Spec) (k : Family) :
    partnerRaster g k = display (postsF g k) := draw_as_display ..

theorem Routes.postsN_ok (a : Routes b g) : ProfileOk (postsN g) := vertical_ok a.north _
theorem Routes.postsF_ok (a : Routes b g) (k : Family) : ProfileOk (postsF g k) := vertical_ok a.south _

theorem ProfileOk.show_nn (h : ProfileOk L) (x θ : ℝ) (i : Place) :
    0 ≤ display L x θ i := mul_nonneg (wave_bounds ..).1 (h.1 _ _)

theorem ProfileOk.show_limited (h : ProfileOk L) (x θ : β → ℝ) (i : Place) :
    Limited (fun y => display L (x y) (θ y) i) :=
  (Limited.range fun y => wave_bounds (θ y) i.2).mul ((h.2 i.1).pre x)

theorem display_neg (L : ProfileAt) (x θ : ℝ) :
    display L x (-θ) = display L x θ := by funext i;simp only [display,wave,cos_neg]

theorem matrix_wave (K : Kernel) (L M : ProfileAt) (x θ y ψ : ℝ) :
    joint K (display L x θ) (display M y ψ) =
      ∑ i, ∑ j, block K i j θ ψ * L x i * M y j := by
  have e (f : Place → ℝ) : ∑ i, f i = ∑ i, ∑ j, f (i,j) := Fintype.sum_prod_type f
  simp only [joint,display,block,e]
  apply Fintype.sum_congr
  intro i
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro j
  simp only [Finset.sum_mul]
  exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring

def intensity (v : Model) (s : Bool) (L M : ProfileAt) (x θ y ψ : ℝ) :=
  joint (v.full s) (display L x 0) (display M y (ψ-θ))

theorem intensity_fold (v : Model) (s : Bool) (L M : ProfileAt) (x θ y ψ : ℝ) :
    (intensity v s L M x θ y ψ + intensity v s L M x (-θ) y ψ)/2 =
      joint (v.full s) (display L x θ) (display M y ψ) := by
  simp only [intensity,matrix_wave,← Finset.sum_add_distrib,Finset.sum_div]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  rw [← block_reflect v s i j θ ψ]
  ring

#print axioms intensity_fold
end N18.Majority

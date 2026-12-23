import N18.Majority.HalfPlane

/-! # Order and linearity of the means on the two copies -/
noncomputable section
namespace N18.Majority
open Real

def SkyBound (f : Test) := ∀ ⦃ι : Type⦄ (z θ : ι → ℝ), Limited z →
    Limited (fun i => f (z i) (θ i))

variable {f g : Test}

theorem SkyBound.add (a : SkyBound f) (b : SkyBound g) :
    SkyBound (fun z θ => f z θ + g z θ) :=
  fun _ z θ h => (a z θ h).add (b z θ h)
theorem SkyBound.sub (a : SkyBound f) (b : SkyBound g) :
    SkyBound (fun z θ => f z θ - g z θ) :=
  fun _ z θ h => (a z θ h).sub (b z θ h)
theorem SkyBound.scale (r : ℝ) (a : SkyBound f) : SkyBound (fun z θ => r*f z θ) :=
  fun _ z θ h => (Limited.const _).mul (a z θ h)
theorem SkyBound.mul (a : SkyBound f) (b : SkyBound g) :
    SkyBound (fun z θ => f z θ * g z θ) :=
  fun _ z θ h => (a z θ h).mul (b z θ h)
theorem SkyBound.clip (a : SkyBound f) : SkyBound (fun z θ => max (f z θ) 0) :=
  fun _ z θ h => (a z θ h).maximum (Limited.const _)
theorem SkyBound.abs (a : SkyBound f) : SkyBound (fun z θ => |f z θ|) :=
  fun _ z θ h => (a z θ h).absolute
theorem SkyBound.neg (a : SkyBound f) : SkyBound (fun z θ => -f z θ) := by
  intro ι z θ h
  simpa only [neg_one_mul] using a.scale (-1) z θ h

theorem BeamForm.bdd (A : BeamForm) : SkyBound A.val := by
  intro ι z θ h
  exact ((((Limited.const _).mul (Limited.rad z)).mul (Limited.cosine θ)).add
    (((Limited.const _).mul (Limited.rad z)).mul ⟨1,fun i => abs_sin_le_one (θ i)⟩)).add
      ((Limited.const _).mul h)

theorem beam_sign_bdd (B : BeamForm) : SkyBound (fun z θ => sign (beamAnswer B z θ)) := by
  intro ι z θ _
  exact (Limited.of_fintype sign).pre (fun i => beamAnswer B (z i) (θ i))

def sliceMean (j : ℝ → ℝ) (f : Test) := height (fun x => longitude (f (j x)))

theorem SkyBound.slices (a : SkyBound f) {j : ℝ → ℝ}
    (hj : Limited (fun x => j (Int.fract x))) :
    Limited (fun x => longitude (f (j (Int.fract x)))) :=
  Limited.expect _ _ (a _ _ (hj.pre Prod.fst))

theorem sliceMean_mono (a : SkyBound f) (b : SkyBound g) (h : ∀ z θ, f z θ ≤ g z θ)
    {j : ℝ → ℝ} (hj : Limited (fun x => j (Int.fract x))) : sliceMean j f ≤ sliceMean j g :=
  height_mono_on (a.slices hj) (b.slices hj) fun z _ _ =>
    longitude.mono (a _ _ (Limited.const _)) (b _ _ (Limited.const _)) (h (j z))

theorem wholeNorth_mono (a : SkyBound f) (b : SkyBound g) (h : ∀ z θ, f z θ ≤ g z θ) :
    wholeNorth f ≤ wholeNorth g := sliceMean_mono a b h (j:=id) fract_bounded

theorem wholeSouth_eq (f : Test) :
    wholeSouth f = 1/3*(sliceMean zLow f + sliceMean zLow f + sliceMean zHigh f) :=
  threeSlots_eq (fun z => longitude (f z))

theorem wholeSouth_mono (a : SkyBound f) (b : SkyBound g) (h : ∀ z θ, f z θ ≤ g z θ) :
    wholeSouth f ≤ wholeSouth g := by
  have l := sliceMean_mono a b h (j:=zLow) (Limited.range (fun x =>
    low_range (Int.fract_nonneg x) (Int.fract_lt_one x).le))
  have r := sliceMean_mono a b h (j:=zHigh) (Limited.range (fun x =>
    high_range (Int.fract_nonneg x) (Int.fract_lt_one x).le))
  rw [wholeSouth_eq,wholeSouth_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add l l) r) (by norm_num)

theorem wholeNorth_add (f g : Test) : wholeNorth (fun z θ => f z θ + g z θ) =
    wholeNorth f + wholeNorth g := by simp only [wholeNorth,longitude.add,height.add]
theorem wholeNorth_mul (r : ℝ) (f : Test) : wholeNorth (fun z θ => r*f z θ) =
    r*wholeNorth f := by simp only [wholeNorth,longitude.mul,height.mul]
theorem wholeSouth_add (f g : Test) : wholeSouth (fun z θ => f z θ + g z θ) =
    wholeSouth f + wholeSouth g := by
  simp only [wholeSouth_eq,sliceMean,longitude.add,height.add]
  ring
theorem wholeSouth_mul (r : ℝ) (f : Test) : wholeSouth (fun z θ => r*f z θ) =
    r*wholeSouth f := by
  simp only [wholeSouth_eq,sliceMean,longitude.mul,height.mul]
  ring
theorem wholeSouth_sub (f g : Test) : wholeSouth (fun z θ => f z θ - g z θ) =
    wholeSouth f - wholeSouth g := by
  simp only [wholeSouth_eq,sliceMean,longitude.sub,height.sub]
  ring

#print axioms wholeSouth_mono
end N18.Majority

import N18.Harmonic.Sphere

/-!
# Azimuthal sweeps and the pole case
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory Real Finset
open scoped RealInnerProductSpace InnerProductSpace

theorem length_iso (L : E ≃ₗᵢ[ℝ] E) (x : E) : lengthMass (L x) = lengthMass x := by
  simp only [lengthMass,radial,LinearIsometryEquiv.norm_map]

theorem turn_height (d : ℝ) (x : E) : height (turn d x) = -height x := by
  rw [height,height,LinearIsometryEquiv.norm_map,turn,reflect_lin]
  simp [dot,azAxis,pole,neg_div]

theorem turn_Z (d : ℝ) (x : E) : Z (turn d x) = Z x := by
  rw [Z,Z,turn_height,abs_neg]

theorem turn_Y (d : ℝ) (x : E) : Y (turn d x) = Y x := by
  rw [Y,Y,turn_Z]

theorem flip_height (x : E) : height (flipPole x) = height x := by
  rw [height,height,LinearIsometryEquiv.norm_map,flipPole,reflect_lin,dot_self]
  ring

theorem flip_Z (x : E) : Z (flipPole x) = Z x := by rw [Z,Z,flip_height]

theorem flip_Y (x : E) : Y (flipPole x) = Y x := by rw [Y,Y,flip_Z]

theorem Az.flip_cs (A : Az) (x : E) : A.cs (flipPole x) = -A.cs x := by
  rw [cs,cs,flip_height,length_iso,flip_Y]
  have e (v : Direction) (h : dot v pole=0) : charge v (flipPole x) = -charge v x := by
    unfold charge
    rw [flipPole,reflect_lin,h,radial,radial,LinearIsometryEquiv.norm_map]
    ring
  rw [lin2,lin2,e first (by norm_num [dot,first,pole]),e second (by norm_num [dot,second,pole])]
  ring

theorem Az.flip_X (A : Az) (m : Bool) (x : E) : A.X m (flipPole x) = -A.X m x := by
  rw [X,X,ax,ax,A.flip_cs,neg_div]

theorem Az.flip_V (A : Az) (m : Bool) (x : E) : A.V m (flipPole x) = A.V m x := by
  simp only [V,wave,sn,flip_cs,neg_sq]

theorem Az.phase (A : Az) (x : E) (hx : lengthMass x*Y x ≠ 0) :
    ∃ θ : ℝ, ∀ d : ℝ, A.cs (turn d x) = cos (θ+d) := by
  let u : Direction := ⟨A.a,-A.b,0,by simp [A.unit]⟩
  let L := orient (-height x)
  let a := L*(u.x*charge first x+u.y*charge second x)
  let b := L*(u.x*charge second x-u.y*charge first x)
  have e : a^2+b^2=(lengthMass x*Y x)^2 := by
    unfold a b L
    rw [mul_pow,orient_sq,one_mul,mul_pow,orient_sq,one_mul]
    dsimp only [u]
    linear_combination (charge first x^2+charge second x^2)*A.unit + flat_length x
  obtain ⟨θ,hθ⟩ := on_circle (mul_nonneg (length_nonneg x) (Y_nn x)) e
  refine ⟨θ,fun d => ?_⟩
  rw [cs,turn_height,length_iso,turn_Y,div_eq_iff hx,mul_comm (cos _),← hθ]
  have el : A.lin2 (turn d x) = flatten u (turn d x) := by
    simp [lin2,flatten,u]
  rw [el,turn_flatten]
  unfold a b L
  ring

theorem Az.turn_xy (A : Az) (m : Bool) (x : E) (hx : lengthMass x*Y x ≠ 0) :
    ∃ θ : ℝ, ∀ d : ℝ, A.X m (turn d x) = cos (θ+d)/dil m ∧
      A.V m (turn d x) = if m then cos (2*(θ+d))/dil m else 0 := by
  obtain ⟨θ,hθ⟩ := A.phase x hx
  refine ⟨θ,fun d => ?_⟩
  rw [X,ax,V_eq _ _ _ (by rwa [length_iso,turn_Y]),hθ,ay,cos_two_mul]
  exact ⟨rfl,rfl⟩

def spins (f : E → ℝ) (n : ℕ) (x : E) :=
  ∑ i ∈ range (n+n), (f (turn (i*(2*Quadrature.step n)) x) +
    f (flipPole (turn (i*(2*Quadrature.step n)) x)))

theorem spins_mean {f : E → ℝ} (hf : Integrable f) (n : ℕ) :
    Integrable (spins f n) ∧
    (∫ x, spins f n x) = 2*((n+n:ℕ):ℝ) * ∫ x, f x := by
  let g := fun x => f x + f (flipPole x)
  have hg : Integrable g :=
    hf.add (flipPole.measurePreserving.integrable_comp_of_integrable hf)
  have hi (i : ℕ) : Integrable (fun x => g (turn (i*(2*Quadrature.step n)) x)) :=
    (turn _).measurePreserving.integrable_comp_of_integrable hg
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  change (∫ x, ∑ i ∈ range (n+n), g (turn (i*(2*Quadrature.step n)) x)) = _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [change_var _ g,sum_const,card_range,nsmul_eq_mul]
  unfold g
  have hf' : Integrable (fun x => f (flipPole x)) := flipPole.measurePreserving.integrable_comp_of_integrable hf
  rw [integral_add hf hf',change_var]
  ring

end N18.Harmonic

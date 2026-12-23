import N18.Harmonic.Flat
import N18.Harmonic.Latitude

/-!
# Support tests for the cut inequalities
-/
noncomputable section
namespace N18.Harmonic

namespace Angle

theorem affine_test {f : Test} (a b c : ℝ) (h : ∀ x y, f x y = a+b*x+c*y) :
    Supports f := fun x y => ⟨a,b,c,h x y,fun _ _ => (h _ _).ge⟩

variable {f g : Test}

theorem Supports.plus (h : Supports f) (k : Supports g) :
    Supports (fun x y => f x y + g x y) := by
  intro x y
  obtain ⟨a,b,c,e,l⟩ := h x y
  obtain ⟨r,s,t,e',l'⟩ := k x y
  refine ⟨a+r,b+s,c+t,by dsimp only;rw [e,e'];ring,fun u v => ?_⟩
  linarith only [l u v,l' u v]

theorem Supports.flip (h : Supports f) : Supports (fun x y => f (-x) y) := by
  intro x y
  obtain ⟨a,b,c,e,l⟩ := h (-x) y
  refine ⟨a,-b,c,by dsimp only;rw [e];ring,fun u v => ?_⟩
  linarith only [l (-u) v]

theorem Supports.scale (h : Supports f) {w : ℝ} (hw : 0 ≤ w) :
    Supports (fun x y => w*f x y) := by
  intro x y
  obtain ⟨a,b,c,e,l⟩ := h x y
  refine ⟨w*a,w*b,w*c,by dsimp only;rw [e];ring,fun u v => ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (l u v) hw]

theorem Supports.max (h : Supports f) (k : Supports g) :
    Supports (fun x y => max (f x y) (g x y)) := by
  intro x y
  rcases le_total (g x y) (f x y) with e|e
  · obtain ⟨a,b,c,l,r⟩ := h x y
    exact ⟨a,b,c,(max_eq_left e).trans l,fun u v => (r u v).trans (le_max_left ..)⟩
  · obtain ⟨a,b,c,l,r⟩ := k x y
    exact ⟨a,b,c,(max_eq_right e).trans l,fun u v => (r u v).trans (le_max_right ..)⟩

theorem supports_demand (j : Bool) (D c s t h z y : ℝ) :
    Supports (fun x _ => demand j D c s t h z y x) := by
  unfold demand quoteAt
  apply Supports.plus
  · apply Supports.max
    · exact affine_test (c*z) 0 0 fun _ _ => by ring
    · simp only [abs_eq_max_neg]
      apply Supports.max
      · exact affine_test (t*z) (s*h*y*D) 0 fun _ _ => by ring
      · exact affine_test (-(t*z)) (-(s*h*y*D)) 0 fun _ _ => by ring
  · exact affine_test (sg j * (c*z)) 0 0 fun _ _ => by ring

def sym (f : Test) (x y : ℝ) := f x y + f (-x) y

theorem mirror_sym (f : Test) : Mirror (sym f) := by
  intro x y
  rw [sym,sym,neg_neg,add_comm]

end Angle

def supportTest (m j : Bool) (c s t h α : ℝ) (v : Vec) (z y : ℝ) : Angle.Test :=
  fun x u => max (α * demand j (dil m) c s t h z y x) (pairing v (atomAt z x u))

def score (α : ℝ) (v : Vec) (P : Lat → Ray → ℝ) (p : Lat) (r : Ray) :=
  max (α * P p r) (pairing v (feature p r))

variable {m j : Bool} {v : Vec} {c s t h α z y : ℝ}

theorem test_support (hv : Flat v) (ha : 0 ≤ α) :
    Angle.Supports (supportTest m j c s t h α v z y) := by
  obtain ⟨a,b,d,e⟩ := hv.plane z
  exact ((Angle.supports_demand j (dil m) c s t h z y).scale ha).max
    (Angle.affine_test (f:=fun x y => pairing v (atomAt z x y)) a b d e)

theorem test_along (m j : Bool) (v : Vec) (c s t h : ℝ) (ha : 0 ≤ α)
    {p q : Lat} (hp : p.check = true) (hn : p.next q = true) (u : Mix)
    (a b x f : ℝ) :
    supportTest m j c s t h α v (u.avg p.Z q.Z) (u.avg a b) x f ≤
      u.avg (supportTest m j c s t h α v p.Z a x f) (supportTest m j c s t h α v q.Z b x f) := by
  have hl : atKnot p.j.castSucc ≤ p.Z := coord_mono.monotone
    (of_decide_eq_true hp).1
  have hr : q.Z ≤ atKnot p.j.succ := coord_mono.monotone
    ((of_decide_eq_true (Bool.and_eq_true _ _|>.mp hn).1).2)
  have he : p.Z < q.Z := (Lat.link hn).1
  unfold supportTest
  rw [atomAt_linear hl hr he.le]
  refine le_trans (max_le_max ?_ le_rfl) (u.clip ..)
  rw [u.const_mul]
  apply mul_le_mul_of_nonneg_left _ ha
  unfold demand
  refine le_trans ?_ (quote_mixed ..)
  rw [u.const_mul,u.add,u.const_mul,u.mul,u.mul,u.const_mul]

#print axioms test_along
end N18.Harmonic

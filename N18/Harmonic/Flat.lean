import N18.Harmonic.Point

/-!
# Removing the mixed longitude moment

All prices, rows and columns annihilate the product of the two
harmonics. The projection below has exactly this kernel.
-/
noncomputable section
namespace N18.Harmonic
open Tiny

abbrev Vec := Ix → ℝ

def Flat (v : Vec) := ∀ k : K, v (k,false,false) + v (k,true,true) =
    v (k,false,true) + v (k,true,false)

def project (v : Vec) (i : Ix) :=
  if i.2 = (true,true) then v (i.1,false,true)+v (i.1,true,false)-v (i.1,false,false)
  else v i

def reduced (v : Vec) (i : Ix) :=
  v i - sg i.2.1 * sg i.2.2 * v (i.1,true,true)

def Agree (x y : Vec) := ∀ v : Vec, Flat v → pairing v x = pairing v y

theorem Flat.add {v w : Vec} (h : Flat v) (g : Flat w) : Flat (v+w) := by
  intro k
  simp only [Pi.add_apply]
  linarith only [h k,g k]

theorem Flat.mul {v : Vec} (h : Flat v) (c : ℝ) : Flat (fun i => c*v i) := by
  intro k
  simp only [← mul_add,h k]

theorem Flat.mix {v w : Vec} (h : Flat v) (g : Flat w) (u : Mix) :
    Flat (fun i => u.avg (v i) (w i)) := (h.mul _).add (g.mul _)

theorem flat_rho : Flat rho := by intro k; rfl
theorem flat_zero : Flat 0 := by intro k; rfl

theorem flat_mark (w : Offer) : Flat (mark w) := by
  intro k
  simp [mark,corner]
  ring

theorem flat_row (l : Law) (s : Bool) (i : Ix) : Flat (l.full s i) := by
  intro k
  cases s <;> simp only [Law.full,Bool.false_eq_true,↓reduceIte,augmented,coeff,mat_sum,
    rho,reserve] <;> ring

theorem flat_col (l : Law) (s : Bool) (j : Ix) : Flat (fun i => l.full s i j) := by
  intro k
  obtain ⟨y,(_|_),(_|_)⟩ := j
  all_goals cases s <;> simp [Law.full,augmented,coeff,Law.mat,rho,reserve] <;> ring

theorem flat_bid (l : Law) (δ : ℝ) {v : Vec} (h : Flat v) (i : Ix) (s : Bool) :
    Flat (bid l δ v i s) := by
  have he := (flat_row l s i).mul (δ/rho i)
  cases s
  · exact h.add he
  · exact flat_zero.add he

theorem flat_project (v : Vec) : Flat (project v) := by
  intro k
  simp [project]

theorem Flat.project_eq {v : Vec} (h : Flat v) : project v = v := by
  funext i
  rcases i with ⟨k,(_|_),(_|_)⟩ <;> simp [project]
  linarith only [h k]

theorem reduced_pair (v x : Vec) : pairing v (reduced x) = pairing (project v) x := by
  rw [pairing,pairing,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [sum_four,sum_four]
  simp [project,reduced,sg]
  ring

theorem reduced_agree {x y : Vec} (h : reduced x = reduced y) : Agree x y := by
  intro v hv
  rw [← hv.project_eq,← reduced_pair,← reduced_pair,h]

theorem Agree.refl (x : Vec) : Agree x x := fun _ _ => rfl
theorem Agree.symm {x y : Vec} (h : Agree x y) : Agree y x :=
  fun _ g => (h _ g).symm

theorem Agree.sub {x y z w : Vec} (h : Agree x y) (g : Agree z w) : Agree (x-z) (y-w) := by
  intro v hv
  have aux (x z : Vec) : pairing v (x-z) = pairing v x - pairing v z := by
    simp only [pairing,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [aux,aux,h v hv,g v hv]

theorem Agree.law {x y z w : Vec} (h : Agree x y) (g : Agree z w) (l : Law) (s : Bool) :
    joint (l.full s) x z = joint (l.full s) y w := by
  have aux (u v : Vec) : joint (l.full s) u v = ∑ i, pairing (l.full s i) v * u i := by
    simp only [joint,pairing,Finset.sum_mul]
    exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring
  have aux' (u v : Vec) : joint (l.full s) u v =
      ∑ j, pairing (fun i => l.full s i j) u * v j := by
    simp only [joint,pairing,Finset.sum_mul]
    rw [Finset.sum_comm]
  trans joint (l.full s) x w
  · rw [aux,aux]
    exact Fintype.sum_congr _ _ fun i => congrArg (· * x i) (g _ (flat_row l s i))
  · rw [aux',aux']
    exact Fintype.sum_congr _ _ fun j => congrArg (· * w j) (h _ (flat_col l s j))

theorem Flat.fiber_plane {v : Vec} (h : Flat v) (k : K) (x y : ℝ) :
    fiber v k x y = fiber v k 0 0 +
      (fiber v k 1 0-fiber v k 0 0)*x + (fiber v k 0 1-fiber v k 0 0)*y := by
  unfold fiber
  simp only [sum_four,phi,sg,Bool.false_eq_true,↓reduceIte]
  rw [show v (k,true,true) = v (k,false,true)+v (k,true,false)-v (k,false,false) by
    linarith only [h k]]
  ring

theorem Flat.plane {v : Vec} (h : Flat v) (z : ℝ) :
    ∃ a b c : ℝ, ∀ x y, pairing v (atomAt z x y) = a+b*x+c*y := by
  let g (x y : ℝ) := pairing v (atomAt z x y)
  refine ⟨g 0 0,g 1 0-g 0 0,g 0 1-g 0 0,?_⟩
  intro x y
  simp only [g,point_pairing,← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun k => ?_
  rw [h.fiber_plane k x y]
  ring

#print axioms Agree.law
end N18.Harmonic

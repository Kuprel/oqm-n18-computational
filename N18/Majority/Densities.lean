import N18.Majority.OrbitPairs

/-! # The density on a pair of cylinders -/
noncomputable section
namespace N18.Majority

abbrev Functional (α : Type) := (α → ℝ) →ₗ[ℝ] ℝ

variable {α β : Type}
def imageOf (p : Functional α) (g : α → β) : Functional β where
  toFun f := p (fun x => f (g x))
  map_add' f k := p.map_add (fun x => f (g x)) (fun x => k (g x))
  map_smul' c f := p.map_smul c (fun x => f (g x))

theorem imageOf_eq (p : Functional α) (g : α → β) (f : β → ℝ) :
    imageOf p g f = p (fun x => f (g x)) := rfl

def weightedMean (p : Mean α) (r : α → ℝ) : Functional α where
  toFun f := p (fun x => r x*f x)
  map_add' f g := by
    change p (fun x => r x*(f x+g x)) = p (fun x => r x*f x)+p (fun x => r x*g x)
    simp only [mul_add,p.add]
  map_smul' c f := by
    change p (fun x => r x*(c*f x)) = c*p (fun x => r x*f x)
    simp only [mul_left_comm _ c,p.mul]

def Nonnegative (p : Functional α) := ∀ f, Limited f → (∀ x, 0 ≤ f x) → 0 ≤ p f

theorem Nonnegative.image {p : Functional α} (h : Nonnegative p) (g : α → β) :
    Nonnegative (imageOf p g) := fun _ hl hp => h _ (hl.pre g) fun _ => hp _

variable {L M : ProfileAt} (v : Model) (s : Bool)

def density (L M : ProfileAt) := weightedMean pairMean (rateAt v s L M)

theorem density_eq (L M : ProfileAt) (f : Couple → ℝ) :
    density v s L M f = pairMean (fun r => rateAt v s L M r * f r) := rfl

theorem density_pos (hl : ProfileOk L) (hm : ProfileOk M) : Nonnegative (density v s L M) :=
  fun _ hf hp => pairMean.pos _ ((rate_limited v s hl hm).mul hf)
    fun r => mul_nonneg (rate_nn v s hl hm r) (hp r)

theorem density_turn (hl : ProfileOk L) (hm : ProfileOk M) {f : Couple → ℝ}
    (hf : Limited f) (δ : ℝ) :
    density v s L M (fun r => f (both (turn δ) r)) = density v s L M f := by
  rw [density_eq,density_eq,← pair_turn ((rate_limited v s hl hm).mul hf) δ]
  simp only [rate_turn]

theorem density_invert (L M : ProfileAt) (f : Couple → ℝ) :
    density v s L M (fun r => f (both invert r)) = density v s L M f := by
  rw [density_eq,density_eq,← pair_invert (fun r => rateAt v s L M r*f r)]
  simp only [rate_invert]

theorem independent (f g : Site → ℝ) :
    pairMean (fun z => f z.1 * g z.2) = surfaceMean f * surfaceMean g := by
  simp only [pairMean_eq,surfaceMean.mul,surfaceMean.right]

def atSite (f : Test) (p : Site) := f p.1 p.2

theorem independent_joint (K : Kernel) (A B : Raster) (f g : Test) :
    pairMean (fun z => joint K (A z.1.1 z.1.2) (B z.2.1 z.2.2) *
      (atSite f z.1 * atSite g z.2)) =
    joint K (restrictTo A f) (restrictTo B g) := by
  simp only [joint,Finset.sum_mul,pairMean.sum]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  let X (p : Site) := A p.1 p.2 i * atSite f p
  let Y (p : Site) := B p.1 p.2 j * atSite g p
  calc
    _ = pairMean (fun z => K i j * (X z.1 * Y z.2)) := by
      apply Mean.congr
      intro z
      unfold X Y
      ring
    _ = K i j * restrictTo A f i * restrictTo B g j := by
      rw [pairMean.mul,independent X Y,← mul_assoc]
      rfl

theorem density_fold (L M : ProfileAt) (f g : Test) (hf : ∀ x θ, f x (-θ) = f x θ) :
    density v s L M (fun z => atSite f z.1 * atSite g z.2) =
    joint (v.full s) (restrictTo (display L) f) (restrictTo (display M) g) := by
  let R (z : Couple) := rateAt v s L M z * (atSite f z.1 * atSite g z.2)
  have e : pairMean R = pairMean (fun z => (R z + R (invert z.1,z.2))/2) := by
    rw [pairMean.div,pairMean.add,pair_fold_first R]
    ring
  refine e.trans (Eq.trans ?_ (independent_joint _ _ _ _ _))
  refine pairMean.congr fun z => ?_
  simp only [R,rateAt,invert,atSite,hf]
  rw [← add_mul,← div_mul_eq_mul_div,intensity_fold]

#print axioms density_fold
end N18.Majority

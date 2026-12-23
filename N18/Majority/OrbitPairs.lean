import N18.Majority.Cylinders

/-! # Rotation and reflection of a common pair of longitudes -/
noncomputable section
namespace N18.Majority

abbrev Site := ℝ × ℝ
abbrev Couple := Site × Site

def turn (δ : ℝ) (p : Site) : Site := (p.1,p.2+δ)
def invert (p : Site) : Site := (p.1,-p.2)
def both (g : Site → Site) (p : Couple) : Couple := (g p.1,g p.2)

def surfaceMean : Mean Site := height.prod longitude
def pairMean : Mean Couple := surfaceMean.prod surfaceMean

theorem surfaceMean_eq (f : Site → ℝ) :
    surfaceMean f = height (fun x => longitude fun θ => f (x,θ)) := rfl
theorem pairMean_eq (f : Couple → ℝ) :
    pairMean f = surfaceMean (fun p => surfaceMean fun q => f (p,q)) := rfl

theorem surface_turn {f : Site → ℝ} (hf : Limited f) (δ : ℝ) :
    surfaceMean (fun p => f (turn δ p)) = surfaceMean f :=
  height.congr fun x => phase_shift (hf.pre (fun t => (x,t))) δ

theorem surface_invert (f : Site → ℝ) :
    surfaceMean (fun p => f (invert p)) = surfaceMean f :=
  height.congr fun x => phase_reflect (fun t => f (x,t))

theorem pair_invert (f : Couple → ℝ) :
    pairMean (fun p => f (both invert p)) = pairMean f := by
  rw [pairMean_eq,pairMean_eq,← surface_invert (fun p => surfaceMean fun q => f (p,q))]
  exact surfaceMean.congr fun p => surface_invert fun q => f (invert p,q)

theorem pair_turn {f : Couple → ℝ} (hf : Limited f) (δ : ℝ) :
    pairMean (fun p => f (both (turn δ) p)) = pairMean f := by
  have h := Limited.expect (fun _ : Site => surfaceMean) (fun p q => f (p,q)) hf
  rw [pairMean_eq,pairMean_eq,← surface_turn h δ]
  exact surfaceMean.congr fun p => surface_turn (hf.pre fun q => (turn δ p,q)) δ

theorem pair_fold_first (f : Couple → ℝ) :
    pairMean (fun p => f (invert p.1,p.2)) = pairMean f :=
  surface_invert fun p => surfaceMean fun q => f (p,q)

variable {L M : ProfileAt} (v : Model) (s : Bool)

def rateAt (L M : ProfileAt) (r : Couple) :=
  intensity v s L M r.1.1 r.1.2 r.2.1 r.2.2

theorem rate_nn (hl : ProfileOk L) (hm : ProfileOk M) (r : Couple) :
    0 ≤ rateAt v s L M r :=
  by
    unfold rateAt intensity joint
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    exact mul_nonneg (mul_nonneg (v.full_nn ..) (hl.show_nn ..)) (hm.show_nn ..)

theorem rate_limited (hl : ProfileOk L) (hm : ProfileOk M) : Limited (rateAt v s L M) := by
  unfold rateAt intensity joint
  exact Limited.sum _ _ fun i _ => Limited.sum _ _ fun j _ =>
    ((Limited.const (v.full s i j)).mul (hl.show_limited _ _ i)).mul (hm.show_limited _ _ j)

theorem rate_turn (L M : ProfileAt) (δ : ℝ) (r : Couple) :
    rateAt v s L M (both (turn δ) r) = rateAt v s L M r := by
  simp only [rateAt,both,turn,intensity,add_sub_add_right_eq_sub]

theorem rate_invert (L M : ProfileAt) (r : Couple) :
    rateAt v s L M (both invert r) = rateAt v s L M r := by
  simp only [rateAt,both,invert,intensity,neg_sub_neg]
  rw [← neg_sub,display_neg]

#print axioms pair_turn
#print axioms rate_limited
end N18.Majority

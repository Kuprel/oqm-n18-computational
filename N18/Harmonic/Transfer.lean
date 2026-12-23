import N18.Harmonic.Average

/-!
# From a grid maximum to the integral for every axis and every price
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory

variable {u : Direction} {m j : Bool} {p α : ℝ} {g : Grid}
variable {v : Vec} {P : Lat → Ray → ℝ}

def invoiceAt (a : Axis u) (m : Bool) (p : ℝ) (j : Bool) (α : ℝ) (v : Vec) (x : E) :=
  max (α*need p u j x) (a.A.cost m v x)

theorem invoice_int (a : Axis u) (m : Bool) (p : ℝ) (j : Bool) (α : ℝ) (v : Vec) :
    Integrable (invoiceAt a m p j α v) :=
  ((need_int _ _ _).const_mul _).sup (a.A.cost_int m v)

theorem invoice_eq (a : Axis u) (m : Bool) (p : ℝ) (j : Bool) (α : ℝ) (v : Vec) :
    invoiceAt a m p j α v = a.A.liftTest m (supportTest m j (bias p) (scale p) |u.z| a.h α v) := by
  funext x
  rw [invoiceAt,need_demand a p m,a.A.cost_eq,mul_left_comm α,← mul_max_of_nonneg _ _ (length_nonneg x)]
  rfl

def Transfer (a : Axis u) (m : Bool) (p : ℝ) (j : Bool) (g : Grid) (P : Lat → Ray → ℝ) :=
  ∀ α, 0 ≤ α → ∀ v, Flat v →
    avg (invoiceAt a m p j α v) ≤ expect g (score α v P)

theorem transfer {a : Axis u} (hg : Checked m g)
    (hP : Controls g m j (bias p) (scale p) |u.z| a.h P) :
    Transfer a m p j g P := by
  intro α ha v hv
  obtain ⟨n,hn,he,h⟩ := hg.rule
  obtain ⟨hi,hi'⟩ := spins_mean (invoice_int a m p j α v) n
  have e := row_upper hg hP ha v _ hi (fun x => by
    refine ⟨Y x,Y_nn x,ZY x,?_⟩
    rw [invoice_eq]
    exact spin_upper (n:=n) hg h _ _ _ (test_support hv ha))
  rw [hi',← he] at e
  have hN : 0 < (g.lon.length:ℝ) := Nat.cast_pos.mpr hg.size.1
  rw [avg,div_le_iff₀ denom_gt]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) hN)
  unfold denom
  linarith only [e]

theorem pair_moment (g : Grid) (x : Lat → Ray → ℝ) (v : Vec) :
    pairing v (moment g x) = expect g (fun p r => pairing v (feature p r) * x p r) := by
  simp only [pairing,moment,Finset.sum_mul,← expect_mul,← mul_assoc]
  exact expect_sum _ _

theorem pair_mean (g : Grid) (v : Vec) :
    pairing v (mean g) = expect g (fun p r => pairing v (feature p r)) := by
  simp only [pairing,mean,← expect_mul]
  exact expect_sum _ _

theorem Az.F_sum (A : Az) (m : Bool) (x : E) : ∑ i, A.F m x i = 1 := by
  unfold F atomAt
  rw [Fintype.sum_prod_type_right]
  simp only [← Finset.mul_sum,(tent_unit (Z_nn x) (Z_le x)).2,mul_one]
  rw [sum_four]
  simp only [phi,sg,Bool.false_eq_true,↓reduceIte]
  ring

theorem Az.take_univ (A : Az) (m : Bool) : ∑ i, A.take m Set.univ i = 1 := by
  simp only [take,portion_univ]
  rw [← avg_sum (f:=fun i x => A.vec m x i) (A.int_F m)]
  simp only [vec,← Finset.mul_sum,A.F_sum,mul_one,avg,meanLength]
  exact div_self denom_gt.ne'

theorem cost_ge (A : Az) (m : Bool) (hv : ∀ i, 0 ≤ v i) (x : E) :
    0 ≤ A.cost m v x := by
  unfold Az.cost pairing Az.vec
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i)
    (mul_nonneg (length_nonneg x) (A.F_bound m x i).1)

theorem Checked.feature_ge (hg : Checked m g) {p : Lat} (_hp : p ∈ g.lat)
    {r : Ray} (hr : r ∈ g.lon) (i : Ix) : 0 ≤ feature p r i :=
  mul_nonneg ((wh_nn _).trans (angular_bound r (hg.rays _ hr) i.2)) (p.hat_nn _)

theorem mean_le {a : Axis u} (hg : Checked m g) (h : Transfer a m p j g P)
    (hv : Flat v) (hv' : ∀ i, 0 ≤ v i) :
    pairing v (a.A.take m Set.univ) ≤ pairing v base := by
  have ht := h 0 le_rfl v hv
  have hf : invoiceAt a m p j 0 v = a.A.cost m v := by
    funext x
    rw [invoiceAt,zero_mul,max_eq_right (cost_ge _ _ hv' x)]
  rw [hf] at ht
  rw [← a.A.take_pair _ _ MeasurableSet.univ,portion_univ,← hg.weights,pair_mean]
  refine ht.trans_eq (expect_congr ?_)
  intro l hl r hr
  rw [score,zero_mul,max_eq_right]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hv' _) (hg.feature_ge hl hr i)

#print axioms transfer
theorem mean_agree {a : Axis u} (hg : Checked m g) (h : Transfer a m p j g P) :
    Agree (a.A.take m Set.univ) base := by
  intro v hv
  let c := ∑ i, |v i|
  have hc (i : Ix) : |v i| ≤ c :=
    Finset.single_le_sum (f:=fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have aux (r : ℝ) (he : ∀ i, 0 ≤ c+r*v i) :
      r*pairing v (a.A.take m Set.univ) ≤ r*pairing v base := by
    have hf : Flat (fun i => c+r*v i) := by
      intro k
      linarith only [congrArg (r*·) (hv k)]
    have hp (x : Vec) (hx : ∑ i, x i = 1) :
        pairing (fun i => c+r*v i) x = c + r*pairing v x := by
      unfold pairing
      simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hx,mul_one,mul_assoc]
    have h' := mean_le hg h hf he
    rw [hp _ (a.A.take_univ _),hp _ base_sum] at h'
    exact le_of_add_le_add_left h'
  have e := aux 1 (fun i => by linarith only [(abs_le.mp (hc i)).1])
  have e' := aux (-1) (fun i => by linarith only [(abs_le.mp (hc i)).2])
  linarith only [e,e']

theorem max_cut_bound {a : Axis u} (hg : Checked m g) (h : Transfer a m p j g P)
    {S : Set E} (hS : MeasurableSet S) (hv : Flat v) (ha : 0 ≤ α) :
    pairing v (a.A.take m S) + α*portion S (need p u j) ≤
      expect g (fun p r => max (pairing v (feature p r) + α*P p r) 0) := by
  let w := fun i => (-1:ℝ)*v i
  have hw : Flat w := hv.mul _
  have e := (portions_max hS ((need_int p u j).const_mul α)
    (a.A.cost_int m w)).trans (h α ha w hw)
  rw [portion_mul,a.A.take_pair _ _ hS.compl] at e
  have he : pairing w (a.A.take m S) + pairing w (a.A.take m Sᶜ) =
      expect g (fun p r => pairing w (feature p r)) := by
    rw [← pair_mean,hg.weights,← mean_agree hg h _ hw,← a.A.take_compl m hS]
    simp only [pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have wn (x : Vec) : pairing w x = -pairing v x := by
    simp only [w,pairing,one_mul,neg_mul,Finset.sum_neg_distrib]
  have hd : expect g (score α w P) =
      expect g (fun p r => max (pairing v (feature p r) + α*P p r) 0) +
      expect g (fun p r => pairing w (feature p r)) := by
    rw [← expect_add]
    apply expect_congr
    intro p _ r _
    rw [score,wn,← max_add_add_right]
    congr 1 <;> ring
  rw [hd,← he] at e
  rw [wn (a.A.take m S)] at e
  linarith only [e]

#print axioms max_cut_bound

end N18.Harmonic

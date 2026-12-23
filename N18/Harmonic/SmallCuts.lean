import N18.Harmonic.Protection
/-!
# Summing the small-cut inequalities

The omitted rows at zero reserve vanish identically. On the other
rows the reserve weights add to at most the threshold.
-/
noncomputable section
namespace N18.Harmonic
open Radial

def rowHit (A : Bool → Matrix) (x y : Vec) (i : Ix) :=
  pairing (A false i) x + pairing (A true i) y

def hits (A : Bool → Matrix) (x y : Vec) := joint (A false) x x + joint (A true) x y

theorem hits_eq (A : Bool → Matrix) (x y : Vec) :
    hits A x y = ∑ i, rowHit A x y i * x i := by
  unfold hits joint rowHit pairing
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [add_mul,Finset.sum_mul,Finset.sum_mul]
  congr 1 <;> exact Fintype.sum_congr _ _ fun _ => by ring

variable {m : Bool} {p δ : ℝ} {u : Direction} {a : Axis u} {v : Vec}
    {A : Bool → Matrix} {x y : Vec} {g : Grid} {P : Bool → Fractions}

theorem row_price (A : Bool → Matrix) (δ : ℝ) (v x y : Vec) (i : Ix) :
    pairing (chargeRow A δ v i false) x + pairing (chargeRow A δ v i true) y =
      pairing v x+(δ/rho i)*rowHit A x y i := by
  simp only [chargeRow,rowHit,pairing,Bool.false_eq_true,↓reduceIte,zero_add,add_mul,
    Finset.sum_add_distrib,mul_add,Finset.mul_sum,mul_assoc,add_assoc]

theorem invoice_row (hp : 1/2 < p) (hq : p < 1)
    (hA : ∀ j i, Flat (A j i)) (hv : Flat v)
    (hP : ∀ j, Transfer a m p j g (P j))
    (h : Invoices g δ A v P) {S T : Set E} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (i : Ix) (hi : 0 < reserve i) :
    pairing v (a.A.take m S)+(δ/rho i)*rowHit A (a.A.take m S) (a.A.take m T) i ≤
      CutCost p u S T + (δ/rho i)*v i := by
  have aux (j : Bool) (R : Set E) (hR : MeasurableSet R) :
      pairing (chargeRow A δ v i j) (a.A.take m R) + portion Rᶜ (need p u j) ≤
      expect g (score 1 (chargeRow A δ v i j) (P j)) := by
    have hf : Flat (chargeRow A δ v i j) := by
      cases j
      · exact hv.add ((hA false i).mul _)
      · exact flat_zero.add ((hA true i).mul _)
    refine le_trans ?_ (hP j 1 zero_le_one _ hf)
    have k := portions_max hR (a.A.cost_int m (chargeRow A δ v i j)) (need_int p u j)
    rw [a.A.take_pair _ _ hR] at k
    unfold invoiceAt
    simpa only [one_mul,max_comm] using k
  have k := (add_le_add (aux false S hs) (aux true T ht)).trans (h i hi)
  rw [add_add_add_comm,row_price] at k
  have e := cut_total hp hq u hs ht
  unfold CutCost at e ⊢
  linarith only [k,e]

theorem sum_invoices {d : ℝ} (hd : 0 < δ) (hx : ∀ i, 0 ≤ x i) (hr : pairing rho x ≤ δ)
    (h₀ : ∀ i, reserve i = 0 → rowHit A x y i = 0 ∧ v i = 0)
    (hc : pairing v x ≤ d)
    (h : ∀ i, 0 < reserve i → pairing v x+(δ/rho i)*rowHit A x y i ≤ d + (δ/rho i)*v i) :
    hits A x y ≤ d := by
  let excessPrice := (d-pairing v x)/δ
  have he : 0 ≤ excessPrice := div_nonneg (sub_nonneg.mpr hc) hd.le
  have row (i : Ix) : rowHit A x y i ≤ v i + excessPrice*rho i := by
    rcases Nat.eq_zero_or_pos (reserve i) with hi|hi
    · rw [(h₀ _ hi).1,(h₀ _ hi).2,zero_add]
      exact mul_nonneg he (rho_nn i)
    have hp : 0 < rho i := div_pos (Nat.cast_pos.mpr hi) (by norm_num [Q])
    have t := h i hi
    field_simp at t
    unfold excessPrice
    field_simp
    linarith only [t]
  rw [hits_eq]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (row i) (hx i)).trans ?_
  have k := mul_le_mul_of_nonneg_left hr he
  have e : excessPrice*δ = d-pairing v x := div_mul_cancel₀ _ hd.ne'
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  change pairing v x + excessPrice*pairing rho x ≤ d
  linarith only [k,e]

#print axioms invoice_row
#print axioms sum_invoices
end N18.Harmonic

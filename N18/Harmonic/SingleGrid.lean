import N18.Harmonic.HarmonicGrid

/-!
# The one-coordinate grids

Here the second coordinate is identically zero. The rounded first
coordinates dominate the enclosing polygon used for the first harmonic.
-/
namespace N18.Harmonic.Angle
open Tiny

def oneRay (m lower i : ℕ) (r : Ray) := decide (0 ≤ X r ∧
  if i = 0 then X r = (U:ℤ) else
    (cosine m (2*i+1) + 5) * U ≤ X r * lower)

def oneCheck (m : ℕ) (q : List Ray) :=
  let low := cosine m 1 - 5
  decide (0 < m ∧ q.length = m+m ∧ 0 ≤ low) &&
  reflectOK q && q.all (fun r => isRay r && decide (Y r = 0)) &&
  (q.take m).zipIdx.all (fun u => oneRay m low.toNat u.2 u.1)

noncomputable section
open Quadrature Real Finset

theorem split_half {q : List Ray} {m : ℕ} (hq : q.length = m+m)
    (hr : reflectOK q = true) {f : Test} (he : Mirror f) :
    onGrid q f = 2 * onGrid (q.take m) f := by
  let g : ℤ × ℤ → ℝ := fun p => f ((p.1:ℝ)/U) ((p.2:ℝ)/U)
  unfold reflectOK at hr
  have h := congrArg (fun l => total (l.take m) g) (beq_iff_eq.mp hr)
  unfold Mirror at he
  simp only [total,← List.map_take,← List.map_drop,List.take_reverse,List.length_map,hq,Nat.add_sub_cancel,List.map_map,
    Function.comp_def,g,Int.cast_neg,neg_div,X_div,Y_div,he,List.map_reverse,List.sum_reverse] at h
  conv_lhs => rw [← List.take_append_drop m q]
  simp only [onGrid,total,List.map_append,List.sum_append,two_mul,h]

theorem oneRay_sound {m i : ℕ} (hm : 0 < m) (hi : i < m) (hl : 0 ≤ cosine m 1 - 5)
    {r : Ray} (hr : oneRay m (cosine m 1 - 5).toNat i r = true) :
    node m i ≤ r.X := by
  simp only [oneRay,decide_eq_true_eq] at hr
  have h := (step_bounds hm)
  have hc : 0 < cos (step m) := cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],h.2.1⟩
  rcases hr with ⟨hx,ht⟩
  by_cases e : i = 0
  · subst i
    rw [if_pos rfl] at ht
    rw [← X_div,ht,node]
    simp [hc.ne']
  rw [if_neg e,Int.toNat_of_nonneg hl] at ht
  have hk : ((cosine m (2*i+1):ℝ)+5) * U ≤ (X r:ℝ)*((cosine m 1:ℝ)-5) := by
    exact_mod_cast ht
  have h₁ := (abs_le.mp (cosine_gap hm (i:=1) (by omega))).1
  have h₂ := (abs_le.mp (cosine_gap hm (i:=2*i+1) (by omega))).2
  have h₃ : cos (step m+i*(2*step m)) * B ≤ (cosine m (2*i+1):ℝ)+5 := by
    push_cast at h₂
    rw [show (2*(i:ℝ)+1)*step m = step m+i*(2*step m) by ring] at h₂
    have := b_pos
    field_simp at h₂
    rw [show step m * (1 + (i:ℝ) * 2) = step m+i*(2*step m) by ring] at h₂
    linarith only [h₂]
  have h₄ : (cosine m 1:ℝ)-5 ≤ cos (step m)*B := by
    rw [Nat.cast_one,one_mul] at h₁
    have := b_pos
    field_simp at h₁
    linarith only [h₁]
  rw [node,← X_div,div_le_div_iff₀ hc u_pos]
  apply le_of_mul_le_mul_right _ b_pos
  linarith only [mul_le_mul_of_nonneg_right h₃ u_pos.le,hk,
    mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ X r by exact_mod_cast hx)]

theorem along {f : Test} (hf : Supports f) : Along (fun x => f x 0) := by
  intro x y a b ha hb e
  obtain ⟨p,r,s,l,h⟩ := hf (a*x+b*y) 0
  dsimp only
  rw [l]
  linarith only [mul_le_mul_of_nonneg_left (h x 0) ha,
    mul_le_mul_of_nonneg_left (h y 0) hb,congrArg (fun z => z*p) e]

theorem monotone_positive {F : ℝ → ℝ} (hc : Along F) (he : ∀ x, F (-x) = F x)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F x ≤ F y := by
  rcases eq_or_lt_of_le (hx.trans hxy) with e|h
  · rw [le_antisymm hxy (by linarith)]
  have a := div_nonneg hx h.le
  simpa only [div_mul_cancel₀ _ h.ne'] using
    hc.contract he (show -1 ≤ x / y by linarith) ((div_le_one h).mpr hxy) y

theorem one_sound {m : ℕ} {q : List Ray} (h : oneCheck m q = true) :
    (∀ r ∈ q, r.Valid) ∧ (∀ f, onGrid q (fun x y => f (-x) y) = onGrid q f) ∧
    Rule q 1 false := by
  simp only [oneCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm,hq,hl⟩,hr⟩,hv⟩,hs⟩ := h
  simp only [List.all_eq_true,isRay,Bool.and_eq_true,decide_eq_true_eq] at hv
  refine ⟨fun _ e => (hv _ e).1,reflect_sum hr,m,hm,hq,?_⟩
  intro f hf he t
  have ht : (q.take m).length = m := by rw [List.length_take,hq,min_eq_left (by omega)]
  simp only [around,div_one,Bool.false_eq_true,↓reduceIte]
  rw [split_half hq hr he,onGrid,total_range,ht]
  refine (orbit_bound (along hf) (fun x => he x 0) hm t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun i hi => ?_
  have hmi := mem_range.mp hi
  have hli : i < (q.take m).length := by rwa [ht]
  let r := (q.take m).getD i default
  have hy : r ∈ q := by
    apply List.mem_of_mem_take (i:=m)
    rw [show r = (q.take m)[i] from List.getD_eq_getElem _ _ hli]
    exact List.getElem_mem hli
  have hy' : r.Y = 0 := by rw [← Y_div,(hv r hy).2,Int.cast_zero,zero_div]
  change f _ 0 ≤ f r.X r.Y
  rw [hy']
  exact monotone_positive (along hf) (fun x => he x 0) (node_nonneg hm i hmi)
    (oneRay_sound hm hmi hl (List.all_eq_true.mp hs _ (get_index hli)))

#print axioms one_sound
end
end N18.Harmonic.Angle

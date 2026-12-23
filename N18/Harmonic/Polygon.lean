import N18.Harmonic.Allowance

/-!
# The polygon inequality for the two angular coordinates
-/
noncomputable section
namespace N18.Harmonic.Angle
open Real Finset Quadrature

theorem actual_period {D : ℝ} {f : Test} (he : Mirror f) :
    Function.Periodic (actualTest D f) π := by
  intro x
  rw [actualTest,actualTest,cos_add_pi,neg_div,he,show 2*(x+π)=2*x+2*π by ring,cos_add_two_pi]

theorem ideal_period {D d : ℝ} {f : Test} (he : Mirror f) :
    Function.Periodic (idealTest D d f) π := by
  intro x
  unfold idealTest ideal approx
  rw [cos_add_pi,neg_div,neg_div,he,show 2*(x+π)=2*x+2*π by ring,cos_add_two_pi]

theorem sum_move {D a : ℝ} (hD : 1 ≤ D) (ha : 0 < a) (hd : |2*a| ≤ 9/4000)
    {n : ℕ} (hn : (n:ℝ)*(2*a) = π) {f : Test} (hf : Supports f) (hg : Guarded f)
    (he : Mirror f) (t : ℝ) :
    around n a (actualTest D f) t ≤ splitScale * around n a (idealTest D (2*a) f) a := by
  let g := idealTest D (2*a) f
  have ap := around_period (actual_period (D:=D) he) hn
  have ip := around_period (ideal_period (D:=D) (d:=2*a) he) hn
  obtain ⟨s,hs,hsa,e⟩ := reduce_angle ha ap t
  let v := (s+a)/(2*a)
  have hv : 0 ≤ v := div_nonneg (by linarith) (by positivity)
  have hv' : v ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < 2*a)).mpr (by linarith)
  have ev : v*(2*a) = s+a := div_mul_cancel₀ _ (by positivity)
  have h (i : ℕ) :
      actualTest D f (s+i*(2*a)) ≤
        splitScale * blend v (fun k => g ((-a+k*(2*a))+i*(2*a))) := by
    have w := move_pay hD hd hv hv' hf hg (s+i*(2*a))
    simpa only [show ∀ k : ℝ, s+i*(2*a)+(k-v)*(2*a) = -a+k*(2*a)+i*(2*a) by
      intro;linarith only [ev]] using w
  rw [← e]
  have q := sum_le_sum (s := range n) fun i _ => h i
  simp only [blend,sum_add_distrib,← Finset.mul_sum] at q
  change around n a (actualTest D f) s ≤ splitScale *
    (outer v*around n a g (-a+ -1*(2*a))+inner v*around n a g (-a+0*(2*a))+
      inner (1-v)*around n a g (-a+1*(2*a))+outer (1-v)*around n a g (-a+2*(2*a))) at q
  have p : Function.Periodic (around n a g) (2*a) := ip
  have p₁ : around n a g (-a) = around n a g a := by simpa only [show -a+2*a=a by ring] using (p (-a)).symm
  rw [show -a+ -1*(2*a) = -a-(2*a) by ring,p.sub_eq,p₁,
    zero_mul,add_zero,p₁,one_mul,p,p₁,show -a+2*(2*a) = a+2*a by ring,p,
    ← add_mul,← add_mul,← add_mul,blend_one,one_mul] at q
  exact q

theorem second_zero {m : ℕ} (hm : 0 < m) (t : ℝ) :
    ∑ i ∈ range (m+m), cos (2*(t+i*(2*step m))) = 0 := by
  have h : 2*((m:ℝ)*(2*step m)) = π := by
    have e := (step_bounds hm).2.2
    push_cast at e
    linarith only [e]
  rw [sum_range_add]
  have e : ∀ i : ℕ, 2*(t+((m+i:ℕ):ℝ)*(2*step m)) = 2*(t+i*(2*step m))+π := by
    intro i
    rw [Nat.cast_add];linarith only [h]
  simp only [e,cos_add_pi,Finset.sum_neg_distrib,add_neg_cancel]



theorem total_range {α : Type} [Inhabited α] (a : List α) (f : α → ℝ) :
    total a f = ∑ i ∈ range a.length, f (a.getD i default) := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons,List.length_cons,Finset.sum_range_succ',ih]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
      Option.getD_some,add_comm]

def Rule (q : List Ray) (D : ℝ) (mode : Bool) : Prop :=
  ∃ m : ℕ, 0 < m ∧ q.length = m+m ∧
  ∀ f : Test, Supports f → Mirror f → ∀ t : ℝ,
    around (m+m) (step m)
      (fun x => f (cos x/D) (if mode then cos (2*x)/D else 0)) t ≤ onGrid q f

theorem orbit_pay {m : ℕ} {q : List Ray} {D : ℝ} (hq : q.length = m+m) (hm : 0 < m)
    (hD : 1 ≤ D) (hd : |2*step m| ≤ 9/4000)
    (hr : ∀ i < q.length, Close D (2*step m) (step m+i*(2*step m)) (q.getD i default))
    {f : Test} (hf : Supports f) (he : Mirror f) (hg : Guarded f) (t : ℝ) :
    around (m+m) (step m) (actualTest D f) t ≤ shrink * onGrid q f := by
  refine (sum_move hD (step_bounds hm).1 hd (step_bounds hm).2.2 hf hg he t).trans ?_
  rw [onGrid,total_range,around,← hq,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => round_pay hf hg (hr _ (mem_range.mp hi))

theorem rule_two {m : ℕ} {q : List Ray} {D : ℝ} (hq : q.length = m+m) (hm : 0 < m)
    (hp : Centered q) (hD : 1 ≤ D) (hd : |2*step m| ≤ 9/4000)
    (hr : ∀ i < q.length, Close D (2*step m) (step m+i*(2*step m)) (q.getD i default)) :
    Rule q D true := by
  refine ⟨m,hm,hq,?_⟩
  intro f hf he t
  obtain ⟨a,c,ha,hs,hg,ho⟩ := ortho hp hf he
  have key := orbit_pay hq hm hD hd hr hs hg (guarded hp ho) t
  rw [ho.1,mul_zero] at key
  have hz : ∑ i ∈ range (m+m), cos (2*(t+i*(2*step m)))/D = 0 := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,second_zero hm,zero_mul]
  simp only [around,actualTest,Finset.sum_add_distrib,Finset.sum_const,card_range,
    nsmul_eq_mul,← Finset.mul_sum,hz,mul_zero,add_zero] at key
  simp only [around,↓reduceIte,ha,hq]
  linarith only [key]

end N18.Harmonic.Angle

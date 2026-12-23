import N18.Harmonic.Allocation
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Paying a single latitude
We use weighted sums of bins. A nominal height is multiplied by each
nonnegative angular feature with downward rounding. At a successful
visit, a distribution on the two chosen levels pays at least the target.
-/
noncomputable section
namespace N18.Harmonic

open Fast
variable {n : ℕ}

def rate (a : Line n) (j : Fin n) (s : SignPair) := wh ((a.get j).get s)

@[simp] theorem vget {α : Type} {n : ℕ} (a : Vector α n) (i : Fin n) :
    a.get i = a[i.val] := rfl

@[simp] theorem get_zero (s : SignPair) : Four.zero.get s = 0 := by
  rcases s with ⟨(_|_),(_|_)⟩ <;> rfl

theorem increment_rate (a : Line n) (i : Fin n) (p : Four) (x : W) (j : Fin n) (s : SignPair) :
    rate (increment a i p x) j s ≤ rate a j s +
      (if j = i then wh (p.get s) * wh x else 0) := by
  simp only [rate,increment,vget,Vector.getElem_set]
  by_cases e : j = i
  · subst j
    rw [if_pos rfl,if_pos rfl,Four.add,get_four]
    exact (wh_add _ _).trans (add_le_add le_rfl ((wh_mul _ _).trans_eq (mul_comm ..)))
  · rw [if_neg (show i.val ≠ j.val from fun h => e (Fin.ext h.symm)),if_neg e,add_zero]

theorem single_visit (a : Line (n+1)) (t : Target) (v : Tally (n+1)) (p : Point)
    (h : (visit a t v p).ok = true)
    {f : SignPair → ℝ} (hf : ∀ i, wh (p.f.get i) ≤ f i)
    {c x : ℝ} (hc : c ≤ wh (t.eval p)) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    v.ok = true ∧ ∃ lo, Alloc (rate a) lo f (fun i => f i*x) (c*x) ∧
      ∀ j i, rate (visit a t v p).bins j i ≤ rate v.bins j i + lo j i := by
  let s := chooseLevel a p (t.eval p) v.hint
  change (v.ok && s.ok) = true at h
  obtain ⟨hv,hs⟩ := Bool.and_eq_true _ _ |>.mp h
  have hw : s.w ≤ d := (choose_bound a p (t.eval p) v.hint hs).1
  have h₀ := wh_nn s.w
  have h₁ : wh s.w ≤ 1 := (wh_mono hw).trans_eq wh_d
  have f₀ : ∀ i, 0 ≤ f i := fun i => (wh_nn _).trans (hf i)
  have up (j : Fin (n+1)) : wh ((a.get j).eval p.f) ≤ ∑ i, rate a j i * f i :=
    (eval_bound _ _).trans <| Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (wh_nn _)
  have pay : c ≤ wh s.w * (∑ i, rate a s.i i * f i) +
      (1-wh s.w) * (∑ i, rate a s.j i * f i) :=
    (hc.trans (choose_bound a p (t.eval p) v.hint hs).2).trans
      (add_le_add (mul_le_mul_of_nonneg_left (up s.i) h₀)
        (mul_le_mul_of_nonneg_left (up s.j) (sub_nonneg.mpr h₁)))
  refine ⟨hv,_,Alloc.pair (rate a) s.i s.j f₀ hx hx' h₀ h₁ pay,?_⟩
  intro j i
  refine (increment_rate (increment v.bins s.i p.f s.w) s.j p.f (d-s.w) j i).trans ?_
  rw [wh_sub hw,wh_d,← add_assoc]
  refine add_le_add ((increment_rate _ _ _ _ _ _).trans (add_le_add le_rfl ?_)) ?_
  · split
    · exact mul_le_mul_of_nonneg_right (hf i) h₀
    · exact le_rfl
  · split
    · exact mul_le_mul_of_nonneg_right (hf i) (sub_nonneg.mpr h₁)
    · exact le_rfl

def total {α : Type} (l : List α) (f : α → ℝ) := (l.map f).sum

@[simp] theorem total_nil {α : Type} (f : α → ℝ) : total [] f = 0 := rfl
@[simp] theorem total_cons {α : Type} (y : α) (l : List α) (f : α → ℝ) :
    total (y::l) f = f y + total l f := by simp [total]


theorem fold_pay {α β L I : Type} [Fintype L] [Fintype I]
    (ys : List α) (start : β) (step : β → α → β) (good : β → Bool)
    (cot : β → L → I → ℝ) (h : L → I → ℝ)
    (f g : α → I → ℝ) (b : α → ℝ)
    (z : ∀ k i, cot start k i = 0)
    (one : ∀ v y, y ∈ ys → good (step v y) = true →
      good v = true ∧ ∃ lo, Alloc h lo (f y) (g y) (b y) ∧
        ∀ k i, cot (step v y) k i ≤ cot v k i + lo k i)
    (ok : good (ys.foldl step start) = true) :
    Alloc h (cot (ys.foldl step start)) (fun i => total ys (fun y => f y i))
      (fun i => total ys (fun y => g y i)) (total ys b) := by
  suffices aux : ∀ v, good (ys.foldl step v) = true → good v = true ∧ ∃ lo,
      Alloc h lo (fun i => total ys (fun y => f y i)) (fun i => total ys (fun y => g y i))
        (total ys b) ∧ ∀ k i, cot (ys.foldl step v) k i ≤ cot v k i + lo k i by
    obtain ⟨_,_,a,r⟩ := aux start ok
    exact a.lower (fun k i => (r k i).trans_eq (by rw [z,zero_add]))
  clear ok z
  induction ys with
  | nil =>
    intro v hv
    refine ⟨hv,0,Alloc.zero h,?_⟩
    simp
  | cons y ys ih =>
    intro v hv
    obtain ⟨hv',lo,a,u⟩ := ih (fun w x hx => one w x (List.mem_cons_of_mem _ hx)) (step v y) hv
    obtain ⟨hv'',j,c,r⟩ := one v y (by simp) hv'
    refine ⟨hv'',j+lo,?_,?_⟩
    · simp only [total_cons]
      exact c.add a
    · intro k i
      exact (u k i).trans ((add_le_add (r k i) le_rfl).trans_eq (add_assoc _ _ _))

theorem tally_alloc (a : Line (n+1)) (t : Target) (ys : List Ray)
    (f : Ray → SignPair → ℝ) (x b : Ray → ℝ)
    (hf : ∀ y ∈ ys, ∀ i, wh ((point y).f.get i) ≤ f y i)
    (hx : ∀ y ∈ ys, 0 ≤ x y ∧ x y ≤ 1)
    (hb : ∀ y ∈ ys, b y ≤ wh (t.eval (point y)))
    (hok : (tally a t (ys.map point)).ok = true) :
    Alloc (rate a) (rate (tally a t (ys.map point)).bins)
      (fun i => total ys (fun y => f y i)) (fun i => total ys (fun y => f y i * x y))
      (total ys (fun y => b y * x y)) := by
  unfold tally at *
  rw [List.foldl_map] at *
  refine fold_pay ys _ _ Tally.ok (fun v => rate v.bins) (rate a)
    f (fun y i => f y i * x y) (fun y => b y*x y) ?_ ?_ hok
  · simp [rate]
  · intro v y hy h
    exact single_visit a t v (point y) h (hf y hy) (hb y hy) (hx y hy).1 (hx y hy).2

end N18.Harmonic

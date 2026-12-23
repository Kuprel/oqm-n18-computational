import N18.Harmonic.Combined

/-!
# Angular grid averages
-/
noncomputable section
namespace N18.Harmonic

variable {α ι : Type} [Fintype ι]

theorem total_mono (a : List α) {f g : α → ℝ} (h : ∀ x ∈ a, f x ≤ g x) :
    total a f ≤ total a g := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons,total_cons]
    exact add_le_add (h _ (by simp)) (ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)))

theorem total_nonneg (a : List α) {f : α → ℝ} (h : ∀ x ∈ a, 0 ≤ f x) :
    0 ≤ total a f := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons]
    exact add_nonneg (h _ (by simp)) (ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)))

theorem total_sum (a : List α) (f : ι → α → ℝ) :
    ∑ i, total a (f i) = total a (fun x => ∑ i, f i x) := by
  induction a with
  | nil => simp
  | cons x xs ih => simp only [total_cons,Finset.sum_add_distrib,ih]

theorem total_const (a : List α) (x : ℝ) : total a (fun _ => x) = a.length*x := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [total_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

variable {g : Grid} {f h : Lat → Ray → ℝ}

theorem expect_congr (e : ∀ z ∈ g.lat, ∀ r ∈ g.lon, f z r = h z r) :
    expect g f = expect g h :=
  total_eq _ fun z hz => congrArg (· * _) (total_eq _ (e z hz))

theorem expect_mono (e : ∀ z ∈ g.lat, ∀ r ∈ g.lon, f z r ≤ h z r) :
    expect g f ≤ expect g h :=
  total_mono _ fun z hz => mul_le_mul_of_nonneg_right (total_mono _ (e z hz))
    (div_nonneg z.weight_nn (Nat.cast_nonneg _))

theorem expect_nonneg (e : ∀ z ∈ g.lat, ∀ r ∈ g.lon, 0 ≤ f z r) :
    0 ≤ expect g f :=
  total_nonneg _ fun z hz => mul_nonneg (total_nonneg _ (e z hz))
    (div_nonneg z.weight_nn (Nat.cast_nonneg _))

theorem expect_add (g : Grid) (f h : Lat → Ray → ℝ) :
    expect g (fun z r => f z r + h z r) = expect g f + expect g h := by
  simp only [expect,total_add,add_mul]

theorem expect_mul (g : Grid) (f : Lat → Ray → ℝ) (a : ℝ) :
    expect g (fun z r => a*f z r) = a * expect g f := by
  unfold expect
  simp only [total_mul_left, mul_assoc]

theorem expect_sum (g : Grid) (f : ι → Lat → Ray → ℝ) :
    ∑ i, expect g (f i) = expect g (fun z r => ∑ i, f i z r) := by
  unfold expect
  rw [total_sum]
  simp only [← Finset.sum_mul, total_sum]

theorem angular_total (r : Ray) : ∑ i, angular r i = 1 := by
  rw [sum_four]
  simp only [angular,phi,sg,Bool.false_eq_true,↓reduceIte]
  ring

def Lat.Normal (z : Lat) := z.l+z.r = 1

theorem feature_total (z : Lat) (hz : z.Normal) (r : Ray) : ∑ i, feature z r i = 1 := by
  rw [Fintype.sum_prod_type_right]
  simp only [feature,feat, ← Finset.mul_sum, show ∑ k, z.hat k = 1 by
    simpa [show z.l+z.r = 1 from hz] using z.hat_eval (fun _ => 1),mul_one]
  exact angular_total r

theorem moment_total (g : Grid) (hg : ∀ z ∈ g.lat, z.Normal) (x : Lat → Ray → ℝ) :
    ∑ i, moment g x i = expect g x := by
  unfold moment
  rw [expect_sum]
  exact expect_congr fun z hz r _ => by rw [← Finset.sum_mul,feature_total z (hg _ hz),one_mul]

theorem moment_nn {x : Lat → Ray → ℝ} (hx : Good g x) (hr : ∀ r ∈ g.lon, r.Valid) (i : Ix) :
    0 ≤ moment g x i :=
  expect_nonneg fun z hz r hy => mul_nonneg
    (mul_nonneg ((wh_nn _).trans (angular_bound r (hr _ hy) i.2)) (z.hat_nn _)) (hx z hz r hy).1

end N18.Harmonic

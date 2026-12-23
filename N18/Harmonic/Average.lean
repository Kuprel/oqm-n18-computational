import N18.Harmonic.DemandMass

/-!
# Normalized integrals and cut moments
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory

def denom : ℝ := 2*Radial.total pole
theorem denom_gt : 0 < denom := mul_pos (by norm_num) (total_pos pole)

def avg (f : E → ℝ) := (∫ x, f x)/denom
def portion (S : Set E) (f : E → ℝ) := avg (S.indicator f)
def Az.vec (A : Az) (m : Bool) (x : E) (i : Ix) := lengthMass x * A.F m x i
def Az.take (A : Az) (m : Bool) (S : Set E) (i : Ix) :=
  portion S (fun x => A.vec m x i)
def Az.cost (A : Az) (m : Bool) (v : Vec) (x : E) := pairing v (A.vec m x)

variable {ι : Type} {S : Set E} {f g : E → ℝ}

theorem avg_mono (hf : Integrable f) (hg : Integrable g) (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (integral_mono hf hg h) denom_gt.le

theorem avg_add (hf : Integrable f) (hg : Integrable g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg,avg,avg,integral_add hf hg,add_div]

theorem avg_mul (c : ℝ) (f : E → ℝ) : avg (fun x => c*f x) = c*avg f := by
  rw [avg,avg,integral_const_mul,mul_div_assoc]

theorem avg_sum [Fintype ι] {f : ι → E → ℝ} (hf : ∀ i, Integrable (f i)) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  simp only [avg,integral_finsetSum _ (fun i _ => hf i),Finset.sum_div]

theorem portion_nn (S : Set E) (h : ∀ x, 0 ≤ f x) : 0 ≤ portion S f :=
  div_nonneg (integral_nonneg fun _ => Set.indicator_nonneg (fun x _ => h x) _) denom_gt.le

theorem portion_add (hs : MeasurableSet S) (hf : Integrable f) (hg : Integrable g) :
    portion S (fun x => f x+g x) = portion S f+portion S g := by
  unfold portion
  rw [← avg_add (hf.indicator hs) (hg.indicator hs)]
  congr 1
  ext x
  by_cases h : x ∈ S <;> simp [h]

theorem portion_mul (S : Set E) (c : ℝ) (f : E → ℝ) :
    portion S (fun x => c*f x) = c*portion S f := by
  unfold portion
  rw [← avg_mul]
  congr 1
  ext x
  by_cases h : x ∈ S <;> simp [h]

theorem portion_sum [Fintype ι] {f : ι → E → ℝ} (hs : MeasurableSet S)
    (hf : ∀ i, Integrable (f i)) :
    portion S (fun x => ∑ i, f i x) = ∑ i, portion S (f i) := by
  unfold portion
  rw [← avg_sum (fun i => (hf i).indicator hs)]
  congr 1
  ext x
  by_cases h : x ∈ S <;> simp [h]

theorem portion_compl (hs : MeasurableSet S) (hf : Integrable f) :
    portion S f + portion Sᶜ f = avg f := by
  unfold portion
  rw [← avg_add (hf.indicator hs) (hf.indicator hs.compl)]
  congr 1
  ext x
  by_cases h : x ∈ S <;> simp [h]

@[simp] theorem portion_univ (f : E → ℝ) : portion Set.univ f = avg f := by
  simp [portion]

theorem portions_max (hs : MeasurableSet S) (hf : Integrable f) (hg : Integrable g) :
    portion S f + portion Sᶜ g ≤ avg (fun x => max (f x) (g x)) := by
  unfold portion
  rw [← avg_add (hf.indicator hs) (hg.indicator hs.compl)]
  apply avg_mono ((hf.indicator hs).add (hg.indicator hs.compl)) (hf.sup hg)
  intro x
  by_cases h : x ∈ S <;> simp [h]

theorem Az.cost_eq (A : Az) (m : Bool) (v : Vec) (x : E) :
    A.cost m v x = lengthMass x * pairing v (A.F m x) := by
  simp only [cost,vec,pairing,Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => mul_left_comm _ _ _

theorem Az.cost_int (A : Az) (m : Bool) (v : Vec) : Integrable (A.cost m v) :=
  integrable_finsetSum Finset.univ (fun i _ => (A.int_F m i).const_mul (v i))

theorem Az.take_nn (A : Az) (m : Bool) (S : Set E) (i : Ix) : 0 ≤ A.take m S i :=
  portion_nn _ fun x => mul_nonneg (length_nonneg x) (A.F_bound m x i).1

theorem Az.take_pair (A : Az) (m : Bool) (v : Vec) (hs : MeasurableSet S) :
    portion S (A.cost m v) = pairing v (A.take m S) := by
  unfold cost pairing take vec
  rw [portion_sum (f:=fun i x => v i * (lengthMass x * A.F m x i)) hs
    (fun i => (A.int_F m i).const_mul (v i))]
  simp only [portion_mul]

theorem Az.take_compl (A : Az) (m : Bool) (hs : MeasurableSet S) :
    A.take m S+A.take m Sᶜ = A.take m Set.univ := by
  funext i
  rw [Pi.add_apply,take,take,take,portion_univ]
  exact portion_compl hs (A.int_F m i)

theorem need_unit {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    avg (need p u false)+avg (need p u true)=1 := by
  rw [avg,avg,← add_div,need_total hp hq]
  exact div_self denom_gt.ne'

end N18.Harmonic

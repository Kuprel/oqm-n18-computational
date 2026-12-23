import N18.Radial.ChartTinyClaim
import N18.Radial.ChartTinyScenario

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

def swap (i : Axis) : Axis := (i.1,!i.2.1,i.2.2)
theorem swap_swap (i : Axis) : swap (swap i) = i := by simp [swap]

def symm (K : Rates) := ∀ i j, K i (swap j) = K i j

def twin (m : Axis → ℝ) (i : Axis) := (m i + m (swap i))/2

theorem sum_swap (f : Axis → ℝ) : (∑ i, f (swap i)) = ∑ i, f i :=
  Equiv.sum_comp (⟨swap,swap,swap_swap,swap_swap⟩ : Axis ≃ Axis) f

theorem sum_twin {f : Axis → ℝ} (h : ∀ i, f (swap i) = f i) (m : Axis → ℝ) :
    (∑ i, f i * twin m i) = ∑ i, f i * m i := by
  have g := sum_swap (fun i => f i * m i)
  simp only [h] at g
  simp only [twin,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  rw [g]
  ring

theorem twin_quote {K : Rates} (h : symm K) (m : Axis → ℝ) :
    quote K (twin m) = quote K m := funext fun i => sum_twin (h i) m

theorem twin_quad {K : Rates} (h : symm K) (hs : ∀ i j, K i j = K j i) (m : Axis → ℝ) :
    quadratic K (twin m) = quadratic K m := by
  have eq (s : Axis → ℝ) : quadratic K s = ∑ i, quote K s i * s i := by
    simp only [quadratic,quote,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [eq,eq,twin_quote h]
  refine sum_twin (fun i => ?_) m
  exact Finset.sum_congr rfl fun j _ => by rw [hs,h j,hs]

def mid (i : Axis) (x : Table) := (mark i x + mark (swap i) x)/2
def cost (p : Vector) (d : Table → ℝ) (i : Axis) (x : Table) :=
  (share (Pole.flat p) d i x + share (Pole.flat p) d (swap i) x)/2

def bonus (p : Vector) (d : Table → ℝ) (i : Axis) (a : ℝ) (x : Table) :=
  a*mid i x - cost p d i x

theorem mid_nn (i : Axis) (x : Table) : 0 ≤ mid i x :=
  div_nonneg (add_nonneg (mark_nn _ _) (mark_nn _ _)) (by norm_num)

theorem mid_int (i : Axis) : Integrable (mid i) tableLaw :=
  ((mark_int _).add (mark_int _)).div_const _

theorem mid_total (i : Axis) (A : Set Table) :
    (∫ x in A, mid i x ∂tableLaw) = twin (masses A) i := by
  unfold mid
  rw [integral_div,integral_add (mark_int _).integrableOn (mark_int _).integrableOn]
  rfl

variable {p : Vector} {d : Table → ℝ}
theorem cost_int (hp : ∀ i, 0 < Pole.flat p i) (hm : Measurable d)
    (hi : Integrable d tableLaw) (i : Axis) : Integrable (cost p d i) tableLaw :=
  ((share_int hp hm hi _).add (share_int hp hm hi _)).div_const _

theorem cost_sum (p : Vector) (x : Table) (hd : 0 ≤ d x) :
    (∑ i, Pole.flat p i * cost p d i x) ≤ d x :=
  (sum_twin (f := Pole.flat p) (fun _ => rfl) (fun i => share (Pole.flat p) d i x)).trans_le
    (share_sum x hd)

theorem bonus_le {i : Axis} {a c H : ℝ} {x : Table} (hp : ∀ i, 0 < Pole.flat p i)
    (h : mid i x ≤ H) (hd : c * bill mark (Pole.flat p) x ≤ d x) :
    bonus p d i a x ≤ H * max 0 (a-c) := by
  have hu := share_floor (i := i) hp hd
  have hv := share_floor (i := swap i) hp hd
  have hf := mul_le_mul (le_max_right 0 (a-c)) h (mid_nn _ _) (le_max_left _ _)
  unfold bonus mid cost
  unfold mid at hf
  linarith only [hu,hv,hf]

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

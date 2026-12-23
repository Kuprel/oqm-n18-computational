import N18.Radial.SchurEnvelope

namespace N18.Interpolation.Schur
noncomputable section
open Finset

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

def evaluate (h v : L → ℝ) := ∑ l, h l*v l

def edge (K : L → L → ℝ) (h g : L → ℝ) :=
  evaluate h (fun l => evaluate g (K l))

theorem edge_symm {K : L → L → ℝ} (hs : ∀ l r, K l r = K r l)
    (h g : L → ℝ) : edge K h g = edge K g h := by
  simp only [edge,evaluate,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs i j]
  ring

theorem evaluate_nonneg {h v : L → ℝ} (hh : ∀ l, 0 ≤ h l) (hv : ∀ l, 0 ≤ v l) :
    0 ≤ evaluate h v := sum_nonneg fun l _ => mul_nonneg (hh l) (hv l)

theorem edge_nonneg {K : L → L → ℝ} {h g : L → ℝ}
    (hk : ∀ l r, 0 ≤ K l r) (hh : ∀ l, 0 ≤ h l) (hg : ∀ l, 0 ≤ g l) :
    0 ≤ edge K h g :=
  evaluate_nonneg hh (fun l => evaluate_nonneg hg (hk l))

theorem sum_edges (K : L → L → ℝ) (h : L → ℝ) (g : I → L → ℝ) (x : I → ℝ) :
    (∑ i, edge K h (g i)*x i) =
      evaluate h (fun l => ∑ i, evaluate (g i) (K l)*x i) := by
  unfold edge
  simp only [evaluate,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

/-- A comparison on the feature space implies the two comparisons
needed by the Schur estimate. In particular the features of each cell
may depend on the selected set inside that cell. -/
theorem feature_bounds {K : L → L → ℝ}
    {H : I → L → ℝ} {G : J → L → ℝ}
    {w p : I → ℝ} {z q : J → ℝ} {v : L → ℝ}
    (hk : ∀ l r, 0 ≤ K l r) (hs : ∀ l r, K l r = K r l)
    (hh : ∀ i l, 0 ≤ H i l) (hg : ∀ j l, 0 ≤ G j l)
    (hz : ∀ j, 0 ≤ z j)
    (hn : ∀ i, evaluate (H i) v ≤ p i) (hd : ∀ j, evaluate (G j) v ≤ q j)
    (hv : ∀ l, 0 ≤ v l)
    (upper : ∀ l, (∑ i, evaluate (H i) (K l)*(w i*p i)) +
      (∑ j, evaluate (G j) (K l)*(z j*q j)) ≤ v l) :
    (∀ i, (∑ k, edge K (H i) (H k)*(w k*p k)) +
      (∑ j, edge K (H i) (G j)*z j*q j) ≤ p i) ∧
    (∀ j, (∑ i, edge K (H i) (G j)*(w i*p i)) ≤ q j) := by
  constructor
  · intro i
    simp_rw [mul_assoc (edge K (H i) (G _)) (z _) (q _)]
    rw [sum_edges K _ H (fun k => w k*p k),sum_edges K _ G (fun j => z j*q j)]
    refine le_trans ?_ (hn i)
    unfold evaluate
    rw [← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (upper l) (hh i l)
  · intro j
    simp_rw [edge_symm hs _ (G j)]
    rw [sum_edges K _ H (fun i => w i*p i)]
    refine le_trans ?_ (hd j)
    apply sum_le_sum
    intro l _
    apply mul_le_mul_of_nonneg_left _ (hg j l)
    have h0 (k : J) : 0 ≤ q k := (evaluate_nonneg (hg k) hv).trans (hd k)
    apply le_trans _ (upper l)
    exact le_add_of_nonneg_right (sum_nonneg fun k _ =>
      mul_nonneg (evaluate_nonneg (hg k) (hk l)) (mul_nonneg (hz k) (h0 k)))

/-- Feature envelopes can be computed independently of the selected
part of each cell. The conclusion still uses its true features. -/
theorem feature_cut {K : L → L → ℝ} {H U : I → L → ℝ} {G V : J → L → ℝ}
    {w p x f : I → ℝ} {z q y g : J → ℝ} {v : L → ℝ}
    (hk : ∀ l r, 0 ≤ K l r) (hs : ∀ l r, K l r = K r l)
    (hh : ∀ i l, 0 ≤ H i l) (hg : ∀ j l, 0 ≤ G j l)
    (hv : ∀ l, 0 ≤ v l) (hp : ∀ i, 0 < p i)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j)
    (hn : ∀ i, evaluate (H i) v ≤ p i) (hd : ∀ j, evaluate (G j) v ≤ q j)
    (hu : ∀ i l, evaluate (H i) (K l) ≤ U i l)
    (hv' : ∀ j l, evaluate (G j) (K l) ≤ V j l)
    (upper : ∀ l, (∑ i, U i l*(w i*p i)) + (∑ j, V j l*(z j*q j)) ≤ v l)
    (hf : ∀ i, 0 ≤ f i) (cost : ∀ i, (x i)^2 ≤ w i*(2*f i))
    (gain : ∀ j, 2*(y j*(∑ i, edge K (H i) (G j)*x i) - g j) ≤
      z j*(∑ i, edge K (H i) (G j)*x i)^2) :
    (∑ i, ∑ k, edge K (H i) (H k)*x i*x k)/2 +
      (∑ j, y j*(∑ i, edge K (H i) (G j)*x i)) ≤ (∑ i, f i) + ∑ j, g j := by
  have hq (j : J) : 0 ≤ q j := (evaluate_nonneg (hg j) hv).trans (hd j)
  have up (l : L) : (∑ i, evaluate (H i) (K l)*(w i*p i)) +
      (∑ j, evaluate (G j) (K l)*(z j*q j)) ≤ v l := by
    refine le_trans (add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun j _ => ?_)) (upper l)
    · exact mul_le_mul_of_nonneg_right (hu i l) (mul_nonneg (hw i) (hp i).le)
    · exact mul_le_mul_of_nonneg_right (hv' j l) (mul_nonneg (hz j) (hq j))
  obtain ⟨row,col⟩ := feature_bounds hk hs hh hg hz hn hd hv up
  exact mixed (A := fun i k => edge K (H i) (H k))
    (B := fun i j => edge K (H i) (G j))
    (fun i k => edge_nonneg hk (hh i) (hh k)) (fun i k => edge_symm hs (H i) (H k))
    (fun i j => edge_nonneg hk (hh i) (hg j)) hp hw hz row col hf cost gain

end
end N18.Interpolation.Schur

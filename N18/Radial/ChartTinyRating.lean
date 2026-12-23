import N18.Radial.ChartTinyBarrier

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


section Algebra
variable {I : Type} [Fintype I] {K : I → I → ℝ} {x q p r : I → ℝ}

/-- Twice the cost allowance for test prices q. -/
def allowance (p r q : I → ℝ) := ∑ i, (r i / p i)*q i^2

theorem quadratic_quote (K : I → I → ℝ) (x : I → ℝ) :
    quadratic K x = ∑ i, quote K x i * x i := by
  simp only [quadratic,quote,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Schur comparison with mixed tests. At each coordinate either the
quadratic comparison is evaluated at x itself, or the same row price
is obtained on x and on its replacement. -/
theorem touch
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 ≤ r i)
    (row : ∀ i, quote K r i ≤ p i)
    (test : ∀ i, x i = (r i/p i)*q i ∨
      q i = quote K x i ∧ q i = quote K (fun j => (r j/p j)*q j) i) :
    quadratic K x + allowance p r q ≤ 2*∑ i, q i * x i := by
  let w (i : I) := r i/p i
  let y (i : I) := w i*q i
  let z (i : I) := x i-y i
  have hw (i : I) : 0 ≤ w i := div_nonneg (hr i) (hp i).le
  have bound : quadratic K y ≤ allowance p r q := by
    refine Schur.weighted hk hs hp hw
      (fun i => mul_nonneg (hw i) (sq_nonneg (q i))) ?_ ?_
    · intro i
      change (w i*q i)^2 ≤ w i*(w i*q i^2)
      exact le_of_eq (by ring)
    intro i
    simp only [w,div_mul_cancel₀ _ (hp _).ne']
    exact row i
  have e : z+y = x := by
    funext i
    exact sub_add_cancel _ _
  have hz : quadratic K z = 0 := by
    rw [quadratic_quote]
    refine sum_eq_zero fun i _ => ?_
    rcases test i with h|⟨h,h'⟩
    · have he : z i = 0 := sub_eq_zero.mpr h
      rw [he,mul_zero]
    change q i = quote K y i at h'
    rw [← e,quote_add,h',add_comm,left_eq_add] at h
    rw [h,zero_mul]
  have cross : (∑ i, quote K y i * z i) = ∑ i, q i * z i := by
    refine sum_congr rfl fun i _ => ?_
    rcases test i with h|⟨_,h'⟩
    · have he : z i = 0 := sub_eq_zero.mpr h
      rw [he,mul_zero,mul_zero]
    exact congrArg (· * z i) h'.symm
  have t := quadratic_add hs z y
  rw [e,hz,zero_add,cross] at t
  have j : (∑ i, q i * z i) = (∑ i, q i*x i) - allowance p r q := by
    rw [allowance,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold z y w
    ring
  linarith only [bound,t,j]

end Algebra

def partner (i : Axis) : Prop := 9 ≤ i.1.val

def Eligible (u q : Axis → ℝ) : Prop :=
  ∀ i, 0 ≤ q i ∧ (partner i → q i ≤ u i)

def Rating (D : Set Table) (d : Table → ℝ) (u p r : Axis → ℝ) : Prop :=
  ∀ q, Eligible u q → Major D (fun x => bill mark q x - d x) (allowance p r q / 2)

theorem Obstruction.rated {A D : Set Table} {K : Rates} {d : Table → ℝ}
    {p r u : Axis → ℝ} (h : Obstruction K d A)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hh : ∀ i j, partner i → partner j → K i j = 0)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 ≤ r i) (hn : ∀ i, ¬partner i → 0 < r i)
    (row : ∀ i, quote K r i ≤ p i) (hi : Integrable d tableLaw)
    (inside : ∀ x ∈ A, Mesh.Interior x.1.1 → x ∈ D)
    (cap : ∀ i, partner i → quote K (masses A) i ≤ u i)
    (rating : Rating D d u p r) : False := by
  classical
  let m := masses A
  let q (i : Axis) := if partner i then quote K m i else m i/(r i/p i)
  have hq : Eligible u q := by
    intro i
    unfold q
    split
    · next e =>
      exact ⟨sum_nonneg fun j _ => mul_nonneg (hk i j) (masses_nn A j),fun _ => cap i e⟩
    · next e =>
      exact ⟨div_nonneg (masses_nn A i) (div_nonneg (hr i) (hp i).le),fun f => (e f).elim⟩
  have eq (i : Axis) (e : ¬partner i) : m i = (r i/p i)*q i := by
    unfold q
    rw [if_neg e,mul_div_cancel₀ _ (div_pos (hn i e) (hp i)).ne']
  have le : quadratic K m + allowance p r q ≤ 2*∑ i, q i * m i := by
    refine touch hk hs hp hr row fun i => ?_
    by_cases e : partner i
    · have ei : q i = quote K m i := if_pos e
      refine Or.inr ⟨ei,ei.trans ?_⟩
      refine sum_congr rfl fun j _ => ?_
      by_cases f : partner j
      · rw [hh i j e f,zero_mul,zero_mul]
      exact congrArg (K i j * ·) (eq j f)
    exact Or.inl (eq i e)
  have g := (rating q hq).on_interior ((bill_int mark_int q).sub hi) h.meas inside
  rw [integral_sub (bill_int mark_int q).integrableOn hi.integrableOn,bill_integral mark_int] at g
  change (∑ i, q i * m i) - _ ≤ _ at g
  have k := h.bad
  change _ < quadratic K m at k
  linarith only [g,le,k]

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

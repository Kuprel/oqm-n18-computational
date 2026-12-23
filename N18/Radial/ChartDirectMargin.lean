import N18.Radial.ChartRowMass

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Middle
open Real Chord Mesh Ranked Finset N18.Interpolation.LabelLaw.Ball.Offers


variable {K I L R : Type} [Fintype K] [Fintype I] [DecidableEq K]
    [Fintype L] [Fintype R] [LinearOrder R]
    {G : Grid I K} {W w m : K → ℝ} {l ε r δ γ η : ℝ} {S : List Node}
    {H : K → Slices} {ps : List Patch}
    {a : K → Split R} {D : R → L → ℝ} {z : L → ℝ}

/-- A lower demand estimate can pay for interpolation from a vertex.
The north-size discount pays both positive shortfalls and the required margin. -/
def Direct (H : K → Slices) (w : K → ℝ) (l δ r : ℝ) (ps : List Patch) (m : K → ℝ) (η : ℝ) :=
  ∀ s : K → ℝ, (∀ i, 0 ≤ s i) → (∀ i, s i ≤ 1) →
    (∑ i, s i * w i) ∈ Icc l δ →
    (∑ p : K × K, s p.1 * s p.2 * contribution H r ps p) + η ≤ ∑ i, s i * m i

omit [DecidableEq K] in
theorem direct_of_budget (hg : 0 ≤ γ)
    (h : Grid.Budget (contribution H r ps) w δ a D z (fun B =>
      (∑ i, max 0 (B i + γ*w i - m i)) + η ≤ γ*l)) :
    Direct H w l δ r ps m η := by
  obtain ⟨F,⟨hc,hz⟩,hb⟩ := h
  intro s hs hu ht
  let e := fun i => max 0 (F.cost (F.prices D z) a i + γ*w i - m i)
  have he : (∑ i, s i * e i) + η ≤ γ * ∑ i, s i * w i := by
    have k : (∑ i, s i * e i) ≤ ∑ i, e i :=
      sum_le_sum fun i _ => mul_le_of_le_one_left (le_max_left _ _) (hu i)
    exact (add_le_add_left k η).trans (hb.trans (mul_le_mul_of_nonneg_left ht.1 hg))
  have hp : (∑ p : K × K, s p.1 * s p.2 * contribution H r ps p) ≤
      ∑ i, s i * (m i + e i - γ*w i) := by
    refine F.kernel.split_cut (a:=a) (F.priced hc hz) ?_ hs hu ht.2
    intro i
    change F.cost (F.prices D z) a i ≤ _
    have v : F.cost (F.prices D z) a i + γ*w i - m i ≤ e i := le_max_right _ _
    linarith only [v]
  have eq (i : K) : s i * (γ*w i) = γ*(s i*w i) := by ring
  simp only [mul_sub,mul_add,eq,sum_add_distrib,sum_sub_distrib,← mul_sum] at hp
  linarith only [hp,he]

theorem Direct.deficit_le (h : Direct H w l δ r ps m η)
    (C : Grid.Data G W w ε S H ps) {A : Set Table} (ha : MeasurableSet A)
    (hs : NorthSize.q (northTag ⁻¹' A) ∈ Icc (l+ε) δ)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true)
    {F : Field} (hd : Integrable (realize F) tableLaw)
    (ht : (∫ x, realize F x ∂tableLaw) = 1)
    (hm : Compare G W m F (· ≤ ·)) : deficit ps r F A ≤ -η := by
  let B := C.weights.finite C.north C.values
  let Q := B.sample ha hs
  have g := Q.comparison hr hp
  rw [Grid.pad_eq C.first C.second] at g
  have hu := h Q.s Q.nonneg Q.upper Q.size
  have f : Represents (realize F) F := fun _ _ _ _ => rfl
  have e := C.weights.rule.under_ae hd (C.weights.apply (transfer f hm)) A
  have b : (∫ x in A, realize F x ∂tableLaw) + (∫ x in Aᶜ, realize F x ∂tableLaw) = 1 :=
    (integral_add_compl ha hd).trans ht
  have f' : coupled r ps (slices A) + η ≤ ∫ x in A, realize F x ∂tableLaw :=
    ((add_le_add_left g η).trans hu).trans e
  unfold deficit
  linarith only [f',b]

end Chart.Middle
end
end N18.Interpolation.LabelLaw.Ball

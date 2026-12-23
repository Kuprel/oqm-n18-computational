import N18.Radial.ChartTinySurplus
import N18.Radial.ChartTinyReduction

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open N18.Interpolation.LabelLaw.Ball.Offers


/-- A nonnegative majorant on an arbitrary set of labelled sites.
The amount bounds the integral on the whole table. Domains in a cover
need not be measurable or disjoint. -/
def Major (A : Set Table) (F : Table → ℝ) (u : ℝ) : Prop :=
  ∃ G : Table → ℝ, Integrable G tableLaw ∧ (∀ x, 0 ≤ G x) ∧
    (∀ x ∈ A, F x ≤ G x) ∧ (∫ x, G x ∂tableLaw) ≤ u

namespace Major
variable {A B D : Set Table} {F H : Table → ℝ} {u v : ℝ}

theorem integral (h : Major A F u) (hi : IntegrableOn F B tableLaw)
    (sub : ∀ᵐ x ∂tableLaw.restrict B, x ∈ A) :
    (∫ x in B, F x ∂tableLaw) ≤ u := by
  obtain ⟨G,ig,ng,lg,hg⟩ := h
  refine le_trans (integral_mono_ae hi ig.integrableOn ?_)
    ((setIntegral_le_integral ig (ae_of_all _ ng)).trans hg)
  filter_upwards [sub] with x hx
  exact lg x hx

theorem none (h : ∀ x ∈ A, F x ≤ 0) : Major A F 0 :=
  ⟨fun _ => 0,integrable_const _,fun _ => le_rfl,h,by simp⟩

theorem empty : Major ∅ F 0 := none (by simp)

theorem mono (h : Major A F u) (sub : B ⊆ A) (le : ∀ x ∈ B, H x ≤ F x) (hu : u ≤ v) :
    Major B H v := by
  obtain ⟨G,ig,ng,lg,hg⟩ := h
  exact ⟨G,ig,ng,fun x hx => (le x hx).trans (lg x (sub hx)),hg.trans hu⟩

theorem restrict (h : Major A F u) (sub : B ⊆ A) : Major B F u :=
  h.mono sub (fun _ _ => le_rfl) le_rfl

theorem widen (h : Major A F u) (le : u ≤ v) : Major A F v :=
  h.mono (Set.Subset.refl _) (fun _ _ => le_rfl) le

theorem union (h : Major A F u) (k : Major B F v) : Major (A ∪ B) F (u+v) := by
  obtain ⟨G,ig,ng,lg,hg⟩ := h
  obtain ⟨J,ij,nj,lj,hj⟩ := k
  refine ⟨fun x => G x + J x,ig.add ij,fun x => add_nonneg (ng x) (nj x),?_,?_⟩
  · rintro x (ha|hb)
    · exact (lg x ha).trans (le_add_of_nonneg_right (nj x))
    · exact (lj x hb).trans (le_add_of_nonneg_left (ng x))
  rw [integral_add ig ij]
  exact add_le_add hg hj

theorem pair (h : Major A F u) (k : Major B F v)
    (cover : ∀ x ∈ D, x ∈ A ∨ x ∈ B) : Major D F (u+v) :=
  (h.union k).restrict fun x hx => cover x hx

theorem list {I : Type*} {S : I → Set Table} {c : I → ℝ} (l : List I)
    (h : ∀ i ∈ l, Major (S i) F (c i))
    (cover : ∀ x ∈ A, ∃ i ∈ l, x ∈ S i) : Major A F (l.map c).sum := by
  suffices z : Major {x | ∃ i ∈ l, x ∈ S i} F (l.map c).sum from z.restrict fun x => cover x
  clear cover
  induction l with
  | nil => simp [empty]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    refine (h i (List.mem_cons_self ..)).pair
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))) ?_
    rintro x ⟨j,hj,hx⟩
    rcases List.mem_cons.mp hj with e|e
    · exact Or.inl (e ▸ hx)
    · exact Or.inr ⟨j,e,hx⟩

theorem column (s b : Bool) (G : Frame → ℝ)
    (ig : Integrable G uniform) (ng : ∀ R, 0 ≤ G R)
    (h : ∀ x ∈ A, ∃ R, x = tag s b R ∧ F x ≤ G R)
    (pay : (∫ R, G R ∂uniform) ≤ u) : Major A F u := by
  refine ⟨columnValue s b G,column_integrable _ _ ig,?_,?_,?_⟩
  · intro x
    unfold columnValue
    split
    · exact ng _
    · exact le_rfl
  · intro x hx
    obtain ⟨R,rfl,g⟩ := h x hx
    simpa only [tag,columnValue,if_true] using g
  rw [← setIntegral_univ,column_integral _ _ ig MeasurableSet.univ,preimage_univ,setIntegral_univ]
  exact pay

theorem tile (s b : Bool) (E : Set Frame) (hm : MeasurableSet E)
    (G : Frame → ℝ) (ig : Integrable G uniform) (ng : ∀ R, 0 ≤ G R)
    (h : ∀ x ∈ A, ∃ R ∈ E, x = tag s b R ∧ F x ≤ G R)
    (pay : (∫ R in E, G R ∂uniform) ≤ u) : Major A F u := by
  refine column s b (E.indicator G) (ig.indicator hm)
    (fun R => indicator_nonneg (fun i _ => ng i) R) ?_ ?_
  · intro x hx
    obtain ⟨R,hr,e,g⟩ := h x hx
    exact ⟨R,e,by rw [indicator_of_mem hr]; exact g⟩
  rwa [integral_indicator hm]

theorem strip (s b : Bool) (S : Strip) {l r H : ℝ}
    (hl : l ≤ r) (hn : 0 ≤ H)
    (h : ∀ x ∈ A, ∃ R ∈ S.band l r, x = tag s b R ∧ F x ≤ H) :
    Major A F (H * (S.weight * (r-l))) := by
  refine tile s b _ (S.band_meas l r) (fun _ => H) (integrable_const _) (fun _ => hn) h ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (S.mass hl) hn

theorem affine (s b : Bool) (S : Strip) {l r H P Q : ℝ}
    (hl : l ≤ r) (hn : 0 ≤ H) (hq : 0 ≤ Q)
    (h : ∀ x ∈ A, ∃ R ∈ S.band l r, x = tag s b R ∧
      F x ≤ H*max 0 (P-Q*(S.y R-l))) :
    Major A F (H * (S.weight * gain P Q (r-l))/2) := by
  have hv : Integrable (fun R => max 0 (P-Q*(S.y R-l))) uniform :=
    (integrable_const (0:ℝ)).sup
      ((integrable_const P).sub ((S.y_int.sub (integrable_const l)).const_mul Q))
  refine tile s b _ (S.band_meas l r) _ (hv.const_mul H)
    (fun _ => mul_nonneg hn (le_max_left _ _)) h ?_
  rw [integral_const_mul]
  have e := S.excess (P := P) (S.band_meas l r) (Set.Subset.refl _) hl hq
  linarith only [mul_le_mul_of_nonneg_left e hn]

end Major

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

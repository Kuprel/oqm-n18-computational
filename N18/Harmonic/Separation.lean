import N18.Harmonic.Cube

/-!
# Simultaneous transfer of all flat scores

A strict separator would contradict the integrated price inequality
for one test. The same fractions can therefore be used in all rows,
columns, reserve terms and interpolation vertices.
-/
noncomputable section
namespace N18.Harmonic
open Radial Set

theorem split_form (f : (Vec × ℝ) →L[ℝ] ℝ) :
    ∃ v : Vec, ∃ α : ℝ, ∀ (x : Vec) (r : ℝ), f (x,r) = pairing v x + α*r := by
  classical
  let e (i j : Ix) := if j=i then (1:ℝ) else 0
  refine ⟨fun i => f (e i,0),f (0,1),fun x r => ?_⟩
  have basis : (∑ i, x i • (e i,(0:ℝ))) + r • ((0:Vec),(1:ℝ)) = (x,r) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum,Finset.sum_apply,e]
    · simp [Prod.snd_sum]
  conv_lhs => rw [← basis]
  simp only [map_add,map_sum,map_smul,smul_eq_mul,pairing,mul_comm]

def selected (P : Fractions) (v : Vec) (α : ℝ) : Fractions :=
  fun p r => if 0 ≤ pairing v (feature p r) + α*P p r then 1 else 0

theorem selected_mem (P : Fractions) (v : Vec) (α : ℝ) : selected P v α ∈ Icc (0:Fractions) 1 := by
  constructor <;> intro p r <;> simp only [selected,Pi.zero_apply,Pi.one_apply] <;>
    split <;> norm_num

theorem select_score (g : Grid) (P : Fractions) (v : Vec) (α : ℝ) :
    pairing v (moment g (selected P v α)) + α*payment g P (selected P v α) =
      expect g (fun p r => max (pairing v (feature p r)+α*P p r) 0) := by
  unfold payment
  rw [pair_moment,← expect_mul,← expect_add]
  refine expect_congr fun p _ r _ => ?_
  rw [← mul_assoc,← add_mul,selected]
  split
  · rw [mul_one,max_eq_left ‹_›]
  · rw [mul_zero,max_eq_right (le_of_not_ge ‹_›)]

variable {u : Direction} {a : Axis u} {m j : Bool} {p : ℝ} {g : Grid}
    {P : Fractions} {S : Set E}

theorem support_le (hp : 1/2 < p) (hg : Checked m g) (h : Transfer a m p j g P)
    (hS : MeasurableSet S) (v : Vec) (α : ℝ) :
    ∃ w ∈ cube g P, pairing v (reduced (a.A.take m S)) + α * portion S (need p u j) ≤
      pairing v (place g P w).1 + α*(place g P w).2 := by
  let t := max α 0
  let x := selected P (project v) t
  have hx := selected_mem P (project v) t
  have hb := max_cut_bound hg h hS (flat_project v) (le_max_right α 0)
  change pairing (project v) (a.A.take m S) + t * portion S (need p u j) ≤ _ at hb
  rw [← select_score] at hb
  rw [reduced_pair]
  rcases le_total 0 α with ha|ha
  · refine ⟨(x,0),⟨hx,le_rfl,budget_nn g P⟩,?_⟩
    simp only [place,reduced_pair,sub_zero]
    simpa only [x,t,max_eq_left ha] using hb
  · refine ⟨(x,budget g P),⟨hx,budget_nn g P,le_rfl⟩,?_⟩
    have h₁ := mul_nonpos_of_nonpos_of_nonneg ha (portion_nn S (need_nn hp u j))
    have h₂ := mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr (payment_le hx g P))
    simp only [place,reduced_pair]
    change pairing (project v) (a.A.take m S)+t*portion S (need p u j) ≤
      pairing (project v) (moment g x)+t*payment g P x at hb
    have et : t = 0 := max_eq_right ha
    rw [et] at hb
    unfold x at *
    linarith only [hb,h₁,h₂]

theorem simultaneous (hp : 1/2 < p) (hg : Checked m g) (h : Transfer a m p j g P)
    (hS : MeasurableSet S) :
    ∃ x, Good g x ∧ Agree (moment g x) (a.A.take m S) ∧
      portion S (need p u j) ≤ payment g P x := by
  let y := (reduced (a.A.take m S), portion S (need p u j))
  have hy : y ∈ place g P '' cube g P := by
    by_contra hn
    obtain ⟨f,b,hb,he⟩ := geometric_hahn_banach_closed_point (place_convex g P)
      ((cube_compact g P).image (place_cont g P)).isClosed hn
    obtain ⟨v,t,eq⟩ := split_form f
    obtain ⟨w,hw,h'⟩ := support_le hp hg h hS v t
    have ht := (hb _ (mem_image_of_mem _ hw)).trans he
    change f ((place g P w).1,(place g P w).2) < f (y.1,y.2) at ht
    rw [eq,eq] at ht
    exact ht.not_ge h'
  obtain ⟨⟨x,r⟩,⟨⟨hl,hr⟩,h₀,h₁⟩,eq⟩ := hy
  refine ⟨x,fun p _ r _ => ⟨hl p r,hr p r⟩,reduced_agree (congrArg Prod.fst eq),?_⟩
  change 0 ≤ r at h₀
  exact (show payment g P x-r = portion S (need p u j) from congrArg Prod.snd eq).symm.le.trans
    (sub_le_self _ h₀)

#print axioms simultaneous
end N18.Harmonic

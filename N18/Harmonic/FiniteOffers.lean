import N18.Harmonic.Partition
/-!
# Two labels on a finite menu

The first draw is on the northern copy. A Boolean records which
copy the second draw uses. The bit sent to Bob selects one of
these two labels.
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory
open scoped Classical

namespace Menu
variable {p : ℝ} (d : Finset Direction)

theorem label_sum (B : Set (Label d)) (g : Label d → ℝ) :
    ∑ i, B.indicator g i =
      ∑ k, (table d false ⁻¹' B).indicator (fun k => g (table d false k)) k +
      ∑ k, (table d true ⁻¹' B).indicator (fun k => g (table d true k)) k := by
  rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun k => ?_
  have e (j : Bool) :
      (table d j ⁻¹' B).indicator (fun k => g (table d j k)) k = B.indicator g (table d j k) := rfl
  rw [Fintype.sum_bool,e,e]
  cases h : answer d k pole <;> simp [table,h,add_comm]

theorem by_cell (hp : 1/2 < p) (hq : p < 1) (u : Direction) (hz : pole ∈ d)
    (hu : ∀ a, steer hp hq u a ∈ d) (j : Bool) (k : Pattern d) :
    payload ((toProbes d).bornMass hp hq u) (table d j k) = portion (cell d k) (need p u j) := by
  rw [portion_cell,table,paired_fee d hp hq u k hz hu]
  cases j <;> simp <;> rfl

theorem by_label (hp : 1/2 < p) (hq : p < 1) (u : Direction) (hz : pole ∈ d)
    (hu : ∀ a, steer hp hq u a ∈ d) (B : Set (Label d)) :
    ∑ i, {i : Label d × Bool | i.1 ∈ B}.indicator ((toProbes d).bornMass hp hq u) i =
      CutCost p u (selected d B false) (selected d B true) := by
  rw [payload_set,label_sum]
  simp only [by_cell d hp hq u hz hu,select_one d _ _ (need_int ..),CutCost]

abbrev Seed := Bool × SeedPair d

def chance (C : Candidate p) (z : Seed d) := boxes d (C.kernel z.1) z.2

def offer (z : Seed d) (b : Bool) : Label d :=
  if b then table d false z.2.1 else table d z.1 z.2.2

theorem chance_nonneg (C : Candidate p) (z : Seed d) : 0 ≤ chance d C z :=
  rectangle_nn _ _ (C.positive z.1)

theorem both_eq (B : Set (Label d)) (C : Candidate p) :
    ∑ z, {z : Seed d | ∀ b, offer d z b ∈ B}.indicator (chance d C) z =
      jointCut C.kernel (selected d B false) (selected d B true) := by
  have e (j : Bool) :
      (∑ k, {z : Seed d | ∀ b, offer d z b ∈ B}.indicator (chance d C) (j,k)) =
        rectangle (selected d B false) (selected d B j) (C.kernel j) := by
    rw [← select_pair d B j (C.integrable j)]
    refine Fintype.sum_congr _ _ fun k => ?_
    have h : (∀ b, offer d (j,k) b ∈ B) ↔ k ∈ selectedPair d B j := by
      simp [Bool.forall_bool,offer,selectedPair,and_comm]
    by_cases hk : k ∈ selectedPair d B j
    · exact (Set.indicator_of_mem (show (j,k) ∈ {z | ∀ b, offer d z b ∈ B} from h.mpr hk) _).trans
        (Set.indicator_of_mem hk _).symm
    · exact (Set.indicator_of_notMem
        (show (j,k) ∉ {z | ∀ b, offer d z b ∈ B} from mt h.mp hk) _).trans
        (Set.indicator_of_notMem hk _).symm
  rw [Fintype.sum_prod_type,Fintype.sum_bool,e,e,add_comm,jointCut]

theorem chance_total (C : Candidate p) : ∑ z, chance d C z = 1 := by
  simpa [selected,C.unit] using both_eq d Set.univ C

end Menu

theorem Candidate.oneBit {p : ℝ} (C : Candidate p) (hp : 1/2 < p) (hq : p < 1) :
    OneBit p := by
  apply of_offers
  intro xs ys
  let t (i : Direction × Bool) := steer hp hq i.1 i.2
  let d := insert pole (ys ∪ (xs ×ˢ Finset.univ).image t)
  have h (u : Direction) (hu : u ∈ xs) (j : Bool) : steer hp hq u j ∈ d := by
    have hj : t (u,j) ∈ (xs ×ˢ Finset.univ).image t :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
  let P := toProbes d
  refine ⟨{
    K := P.Label
    I := Menu.Seed d
    prob := Menu.chance d C
    nonneg := Menu.chance_nonneg d C
    norm := Menu.chance_total d C
    offer := Menu.offer d
    reply := P.response
    mass := P.bornMass hp hq
    pos := fun u _ => P.bornMass_nonneg hp hq u
    one := fun u hu => P.bornMass_unit hp hq u (h u hu)
    forced := ?_
    law := fun u hu v hv => P.bornMass_law hp hq u (h u hu) v (by simp [d,hv])
  }⟩
  intro u hu B
  rw [Menu.both_eq,Menu.by_label d hp hq u (by simp [d]) (h u hu)]
  exact C.cut _ _ _ (Menu.selected_meas d B _) (Menu.selected_meas d B _)

#print axioms Candidate.oneBit
end N18.Harmonic

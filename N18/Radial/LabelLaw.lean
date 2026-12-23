import N18.Radial.Interpolation
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace N18.Interpolation
open MeasureTheory Set
open scoped Classical
noncomputable section

/-- A common pair of response labels and the law required after selecting
one of them. The labels and the shared seed can have continuous laws.
No choice of measurable matching as a function of Alice's input is needed. -/
structure LabelLaw (p : ℝ) (X : Type) [MeasurableSpace X] where
  pair : Measure (X × X)
  pair_prob : IsProbabilityMeasure pair
  target : Direction → Measure (X × Bool)
  target_prob : ∀ u, IsProbabilityMeasure (target u)
  reply : X → Direction → Bool
  reply_meas : ∀ v, Measurable fun x => reply x v
  law : ∀ u v a b, (target u).real {x | (x.2, reply x.1 v) = (a,b)} = born p u v a b

attribute [instance] LabelLaw.pair_prob LabelLaw.target_prob

namespace LabelLaw

variable {X : Type} [MeasurableSpace X] {p : ℝ}

def Hall (L : LabelLaw p X) : Prop :=
  ∀ u, ∀ A : Set X, MeasurableSet A → L.pair.real (A ×ˢ A) ≤ (L.target u).real (A ×ˢ univ)

section
variable {Y : Type} [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    {μ : Measure X} [IsFiniteMeasure μ]

def atom (μ : Measure X) (f : X → Y) (y : Y) : ℝ := μ.real {x | f x = y}

theorem event {f : X → Y} (hf : Measurable f) (A : Set Y) :
    ∑ y, A.indicator (atom μ f) y = μ.real (f ⁻¹' A) := by
  let g (y : Y) := {x | f x = y ∧ y ∈ A}
  have hd : Pairwise (fun a b => Disjoint (g a) (g b)) := by
    intro a b h
    exact disjoint_left.mpr fun _ ha hb => h (ha.1.symm.trans hb.1)
  have hg (y : Y) : MeasurableSet (g y) := by
    by_cases h : y ∈ A
    · simp only [g,h,and_true]
      exact hf (measurableSet_singleton y)
    · simp [g,h]
  have eq : f ⁻¹' A = ⋃ y, g y := by
    ext x
    simp [g]
  rw [eq, measureReal_iUnion_fintype hd hg]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ A <;> simp [atom,g,hy]

theorem atom_total {f : X → Y} (hf : Measurable f) [IsProbabilityMeasure μ] :
    (∑ y, atom μ f y) = 1 := by
  simpa using event (μ := μ) hf univ

end

variable (L : LabelLaw p X) (ys : Finset Direction)

def table (x : X) (v : ys) : Bool := L.reply x v.val

theorem table_meas : Measurable (L.table ys) :=
  measurable_pi_lambda _ (fun v => L.reply_meas v.val)

def answer (k : ys → Bool) (v : Direction) : Bool :=
  if hv : v ∈ ys then k ⟨v,hv⟩ else false

theorem table_at (x : X) {v : Direction} (hv : v ∈ ys) :
    answer ys (L.table ys x) v = L.reply x v := by
  simp [answer,table,hv]

def pairTable (x : X × X) := (L.table ys x.1,L.table ys x.2)
def selectedTable (x : X × Bool) := (L.table ys x.1,x.2)

theorem pair_meas : Measurable (L.pairTable ys) :=
  ((L.table_meas ys).comp measurable_fst).prodMk ((L.table_meas ys).comp measurable_snd)

theorem selected_meas : Measurable (L.selectedTable ys) :=
  ((L.table_meas ys).comp measurable_fst).prodMk measurable_snd

theorem forced (cuts : L.Hall) (u : Direction) (A : Set (ys → Bool)) :
    ∑ k, {b : (ys → Bool) × (ys → Bool) |
      ∀ a : Bool, (if a then b.1 else b.2) ∈ A}.indicator (atom L.pair (L.pairTable ys)) k ≤
    ∑ k, {b : (ys → Bool) × Bool | b.1 ∈ A}.indicator
      (atom (L.target u) (L.selectedTable ys)) k := by
  rw [event (L.pair_meas ys), event (L.selected_meas ys)]
  have h := cuts u (L.table ys ⁻¹' A) (L.table_meas ys (Set.to_countable A).measurableSet)
  convert h using 2
  · ext x
    simp [pairTable,and_comm]
  · ext x
    simp [selectedTable]

theorem outcomes (u : Direction) {v : Direction} (hv : v ∈ ys) (a b : Bool) :
    ∑ k, atom (L.target u) (L.selectedTable ys) k *
      (if (k.2, answer ys k.1 v) = (a,b) then 1 else 0) = born p u v a b := by
  let A := {k : (ys → Bool) × Bool | (k.2,answer ys k.1 v) = (a,b)}
  calc
    _ = ∑ k, A.indicator (atom (L.target u) (L.selectedTable ys)) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : (k.2,answer ys k.1 v) = (a,b) <;> simp only [A,Set.indicator,
        Set.mem_ofPred_eq,h,if_true,if_false,mul_one,mul_zero]
    _ = (L.target u).real (L.selectedTable ys ⁻¹' A) := event (L.selected_meas ys) _
    _ = _ := by
      rw [← L.law u v a b]
      congr 1
      ext x
      simp [A,selectedTable,L.table_at ys x.1 hv]

theorem toOffers (cuts : L.Hall) (xs : Finset Direction) :
    Nonempty (Offers p xs ys) := by
  refine ⟨{
    K := ys → Bool
    I := (ys → Bool) × (ys → Bool)
    prob := atom L.pair (L.pairTable ys)
    nonneg := fun _ => measureReal_nonneg
    norm := atom_total (L.pair_meas ys)
    offer := fun k a => if a then k.1 else k.2
    reply := answer ys
    mass := fun u => atom (L.target u) (L.selectedTable ys)
    pos := fun _ _ _ => measureReal_nonneg
    one := fun _ _ => atom_total (L.selected_meas ys)
    forced := fun u _ A => L.forced ys cuts u A
    law := fun u _ _ hv a b => L.outcomes ys u hv a b
  }⟩

/-- Checking pairs of equal measurable sets suffices even for an
uncountable family of measurement directions. -/
theorem oneBit (cuts : L.Hall) : OneBit p :=
  of_offers fun xs ys => L.toOffers ys cuts xs

end LabelLaw
end
end N18.Interpolation

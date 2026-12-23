import N18.Radial.SizeCriterion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers
open Phase

abbrev Slices := Bool → Bool → Coords

def slices (A : Set Table) : Slices :=
  fun s b => coordinates (tag s b ⁻¹' A)

namespace Patch
variable (q : Patch) (k : Bool) (X : Coords)

def joined (Y : Slices) :=
  ∑ i, X q.u i * (∑ j, cell k q.a q.b q.c i j * Y q.straight q.positive q.v j)

def taggedPrice (x : Table) :=
  if (x.1.2,x.2) = (q.straight,q.positive) then q.evaluate k X x.1.1 else 0

theorem eval_int (hq : q.check = true) : Integrable (q.evaluate k X) uniform := by
  unfold evaluate
  exact integrable_finsetSum _ fun i _ => (q.multiply_int k hq i).const_mul _

theorem eval_sum (hq : q.check = true) (A : Set Table) :
    (∫ R in tag q.straight q.positive ⁻¹' A, q.evaluate k X R ∂uniform) =
    q.joined k X (slices A) := by
  unfold evaluate
  rw [integral_finsetSum _ fun i _ =>
    ((q.multiply_int k hq i).const_mul (X q.u i)).integrableOn]
  simp only [integral_const_mul,multiply_eq q k hq,joined,slices]

theorem tagged_int (hq : q.check = true) : Integrable (q.taggedPrice k X) tableLaw := by
  have hj := q.eval_int k X hq
  rw [tableLaw,integrable_both,integrable_both,integrable_both]
  cases h₁ : q.straight <;> cases h₂ : q.positive <;>
    simp [taggedPrice,h₁,h₂,hj]

theorem tagged_sum (hq : q.check = true) {A : Set Table} (ha : MeasurableSet A) :
    (∫ x in A, q.taggedPrice k X x ∂tableLaw) = q.joined k X (slices A) := by
  rw [← integral_indicator ha,four ((q.tagged_int k X hq).indicator ha),
    ← q.eval_sum k X hq A,← integral_indicator ((tag_meas _ _) ha)]
  have part (s b : Bool) :
      (fun R => A.indicator (q.taggedPrice k X) (tag s b R)) =
      if (s,b) = (q.straight,q.positive)
      then (tag s b ⁻¹' A).indicator (q.evaluate k X) else 0 := by
    funext R
    have h : q.taggedPrice k X (tag s b R) =
        if (s,b) = (q.straight,q.positive) then q.evaluate k X R else 0 := rfl
    by_cases e : (s,b) = (q.straight,q.positive)
    · rw [if_pos e]
      by_cases ha' : tag s b R ∈ A
      · rw [indicator_of_mem ha',h,if_pos e,indicator_of_mem (show R ∈ tag s b ⁻¹' A from ha')]
      · rw [indicator_of_notMem ha',indicator_of_notMem (show R ∉ tag s b ⁻¹' A from ha')]
    · rw [if_neg e]
      by_cases ha' : tag s b R ∈ A
      · rw [indicator_of_mem ha',h,if_neg e]; rfl
      · rw [indicator_of_notMem ha']; rfl
  unfold northTag
  simp only [part]
  cases h₁ : q.straight <;> cases h₂ : q.positive <;> simp

end Patch

def jointSum (k : Bool) (X : Coords) (Y : Slices) : List Patch → ℝ
  | [] => 0
  | q::ps => q.joined k X Y + jointSum k X Y ps

theorem local_sum {ps : List Patch} (hp : ps.all Patch.check = true) (k : Bool)
    (X : Coords) {A : Set Table} (ha : MeasurableSet A) :
    Integrable (localPrice k X ps) tableLaw ∧
    (∫ x in A, localPrice k X ps x ∂tableLaw) = jointSum k X (slices A) ps := by
  induction ps with
  | nil => exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨i,e⟩ := ih hp.2
    have iq := q.tagged_int k X hp.1
    refine ⟨iq.add i,?_⟩
    change (∫ x in A, q.taggedPrice k X x + localPrice k X ps x ∂tableLaw) = _
    rw [integral_add iq.integrableOn i.integrableOn,q.tagged_sum k X hp.1 ha,e,jointSum]


def coupled (r : ℝ) (ps : List Patch) (Y : Slices) :=
  blend r (jointSum true (Y true true) Y lowPairs)
    (jointSum false (Y true true) Y ps)

theorem coupled_eq {ps : List Patch} (hp : ps.all Patch.check = true) (r : ℝ)
    {A : Set Table} (ha : MeasurableSet A) {E : Set Frame} (he : northTag ⁻¹' A = E)
    (hE : Regular E) :
    (∫ x in A, blend r (price true (Node.coord E) lowPairs x)
      (price false (Node.coord E) ps x) ∂tableLaw) = coupled r ps (slices A) := by
  have l := ((Bool.and_eq_true _ _).mp low_check).1
  obtain ⟨il,el⟩ := local_sum l true (coordinates E) ha
  obtain ⟨ih,eh⟩ := local_sum hp false (coordinates E) ha
  have hn : slices A true true = coordinates E := congrArg coordinates he
  simp only [coupled,hn,blend,localPrice_eq hE.1 hE.2 l,localPrice_eq hE.1 hE.2 hp]
  rw [integral_add (il.const_mul _).integrableOn (ih.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,el,eh]

end Offers
end
end N18.Interpolation.LabelLaw.Ball

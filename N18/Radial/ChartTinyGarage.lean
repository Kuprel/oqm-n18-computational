import N18.Radial.ChartTinyVisits

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


variable {A B D : Set Table} {d : Table → ℝ} {i : Axis} {a c r s : ℝ}

theorem Allows.pair (h : Allows A d i a c r) (k : Allows B d i a c s)
    (cover : ∀ x ∈ D, x ∈ A ∨ x ∈ B) : Allows D d i a c (r+s) := by
  obtain ⟨u,hu,m⟩ := h
  obtain ⟨v,hv,n⟩ := k
  have g {x y : ℝ} (h : x ≤ y) (t : Table) :
      Cap.bonus unit d i x t ≤ Cap.bonus unit d i y t :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right h (Cap.mid_nn _ t)) _
  let z := u+v-a
  have e : z ≤ u := by unfold z; linarith only [hv]
  have f : z ≤ v := by unfold z; linarith only [hu]
  have m' := m.mono (Set.Subset.refl _) (H := Cap.bonus unit d i z) (fun x _ => g e x) le_rfl
  have n' := n.mono (Set.Subset.refl _) (H := Cap.bonus unit d i z) (fun x _ => g f x) le_rfl
  exact ⟨z,e.trans hu,(m'.pair n' cover).widen (le_of_eq (by unfold z; ring))⟩

abbrev Batch := Ring × List Block

def field (S : Strip) (bs : List Block) :=
  {x | ∃ b ∈ bs, x ∈ Cap.region S b.e}

def area (S : Ring → Strip) (vs : List Batch) := {x | ∃ v ∈ vs, x ∈ field (S v.1) v.2}

def cap (vs : List Batch) := massesCap ((vs.flatMap Prod.snd).map Block.e)
def trim (vs : List Batch) (p : Vector) : List Batch :=
  vs.map (fun v => (v.1,v.2.filter fun b => !b.drop p))

def stock (c : Vector) (vs : List Batch) :=
  let h := cap vs
  cache fun i => min (c i) (h i)

def sweep (U : Cells) (c : Vector) : ℕ → List Batch → List Batch
  | 0,vs => vs
  | n+1,vs => sweep U c n (trim vs (ceiling U (stock c vs)))

structure Survey (S : Ring → Strip) (A : Set Table) (d : Table → ℝ) (vs : List Batch) : Prop where
  good : ∀ v ∈ vs, ∀ e ∈ v.2, e.Good (S v.1) d
  site : ∀ᵐ x ∂tableLaw.restrict A, x ∈ area S vs

variable {S : Ring → Strip} {vs : List Batch} {K : Rates} {U : Cells}
namespace Survey
variable (g : Survey S A d vs)
include g

theorem bound (k : Axis) : Cap.twin (masses A) k ≤ Pole.spread (cap vs) k := by
  let D := fun b : Batch => field (S b.1) b.2
  have h := Major.list (A := area S vs) (S := D)
    (c := fun b => (b.2.map (fun E => mean k.2 * (E.e.mass k.1:ℝ))).sum) vs
    (fun b hb => Major.list (S := fun E : Block => Cap.region (S b.1) E.e)
      (c := fun E => mean k.2 * (E.e.mass k.1:ℝ)) b.2
      (fun E he => (g.good b hb E he).bound k) (fun _ h => h))
    (fun _ h => h)
  rw [← Cap.mid_total]
  refine (h.integral (Cap.mid_int k).integrableOn g.site).trans_eq ?_
  rw [Pole.spread,cap,massesCap,cache_eq]
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def]
  clear g h
  induction vs with
  | nil => simp
  | cons b vs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,mul_add,List.map_cons,
      List.sum_cons,ih]
    congr 1
    generalize b.2 = es
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem next (ha : Obstruction K d A) (p : Vector)
    (hp : ∀ i, quote K (masses A) i ≤ Pole.flat p i) : Survey S A d (trim vs p) := by
  refine ⟨?_,?_⟩
  · intro v hv e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact g.good b hb e (List.mem_filter.mp he).1
  filter_upwards [g.site,ae_restrict_mem ha.meas] with x hx hx'
  obtain ⟨b,hb,e,he,hx⟩ := hx
  have hd := (ha.active x hx').trans (bill_mono hp x)
  exact ⟨(b.1,b.2.filter fun B => !B.drop p),List.mem_map_of_mem (f := fun v : Batch =>
    (v.1,v.2.filter fun b => !b.drop p)) hb,e,
    List.mem_filter.mpr ⟨he,(g.good b hb e he).kept p hx hd⟩,hx⟩

theorem sweep_ok (ha : Obstruction K d A) (hu : Cap.symm K) (h : Fits U K)
    {c : Vector} (hc : ∀ i, Cap.twin (masses A) i ≤ Pole.spread c i) (n : ℕ) :
    Survey S A d (sweep U c n vs) := by
  induction n generalizing vs with
  | zero => exact g
  | succ n ih =>
    rw [sweep]
    refine ih (g.next ha _ (Cap.ceiling_ok hu h ha ?_))
    intro i
    rw [Pole.spread,stock,cache_eq,Rat.cast_min,mul_min_of_nonneg _ _ (mean_pos _).le]
    exact le_min (hc i) (g.bound i)

end Survey

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

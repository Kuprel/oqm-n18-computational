import N18.Radial.ChartTinyStage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

abbrev Batch := Ring × List Edge

def area (S : Ring → Strip) (vs : List Batch) := {x | ∃ v ∈ vs, x ∈ field (S v.1) v.2}

def cap (vs : List Batch) := massesCap (vs.flatMap Prod.snd)
def trim (vs : List Batch) (p : Vector) : List Batch :=
  vs.map (fun v => (v.1,prune v.2 p))

def peel (U : Cells) : ℕ → List Batch → List Batch
  | 0,vs => vs
  | n+1,vs => peel U n (trim vs (ceiling U (cap vs)))

structure Survey (S : Ring → Strip) (A : Set Table) (d : Table → ℝ) (vs : List Batch) : Prop where
  good : ∀ v ∈ vs, ∀ e ∈ v.2, Good (S v.1) d e
  site : ∀ᵐ x ∂tableLaw.restrict A, x ∈ area S vs

variable {S : Ring → Strip} {A : Set Table} {d : Table → ℝ} {vs : List Batch}
  {K : Rates} {U : Cells}
namespace Survey
variable (g : Survey S A d vs)
include g

theorem bound (i : Axis) : twin (masses A) i ≤ Pole.spread (cap vs) i := by
  let D := fun b : Batch => field (S b.1) b.2
  have h := Major.list (A := area S vs) (S := D)
    (c := fun b => (b.2.map (fun e => mean i.2 * (e.mass i.1:ℝ))).sum) vs
    (fun b hb => Major.list (S := region (S b.1))
      (c := fun e => mean i.2 * (e.mass i.1:ℝ)) b.2
      (fun e he => (g.good b hb e he).major i) (fun _ h => h))
    (fun _ h => h)
  rw [← mid_total]
  refine (h.integral (mid_int i).integrableOn g.site).trans_eq ?_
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

theorem next (ha : Obstruction K d A) (hk : ∀ i j, 0 ≤ K i j) (p : Vector)
    (hp : ∀ i, quote K (masses A) i ≤ Pole.flat p i) : Survey S A d (trim vs p) := by
  have pp (i : Axis) : 0 ≤ Pole.flat p i :=
    (Finset.sum_nonneg (fun j _ => mul_nonneg (hk i j) (masses_nn A j))).trans (hp i)
  refine ⟨?_,?_⟩
  · intro v hv e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact g.good b hb e (List.mem_filter.mp he).1
  filter_upwards [g.site,ae_restrict_mem ha.meas] with x hx hx'
  obtain ⟨b,hb,e,he,hx⟩ := hx
  have hd := (ha.active x hx').trans (bill_mono hp x)
  exact ⟨_,List.mem_map_of_mem (f := fun v : Batch => (v.1,prune v.2 p)) hb,e,
    List.mem_filter.mpr ⟨he,(g.good b hb e he).cut p pp hx hd⟩,hx⟩

theorem peel_ok (ha : Obstruction K d A) (hk : ∀ i j, 0 ≤ K i j)
    (hu : symm K) (h : Fits U K) (n : ℕ) : Survey S A d (peel U n vs) := by
  induction n generalizing vs with
  | zero => exact g
  | succ n ih =>
    rw [peel]
    exact ih (g.next ha hk _ (ceiling_ok hu h ha (g.bound)))

end Survey

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

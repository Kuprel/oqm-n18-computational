import N18.Radial.ChartTinyPermit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Bank


section Collection
variable {I : Type} {D : Set Table} {A : I → Set Table} {m : I → Axis → ℝ}

def collect (l : List I) (g : I → Axis → ℝ) (i : Axis) := (l.map (fun j => g j i)).sum

theorem collect_cons (j : I) (l : List I) (g : I → Axis → ℝ) :
    collect (j::l) g = g j + collect l g := by
  funext i
  simp [collect]

theorem collect_scale (l : List I) (g : I → Axis → ℝ) (t : ℝ) :
    collect l (fun j i => t*g j i) = fun i => t*collect l g i := by
  induction l with
  | nil => funext i; simp [collect]
  | cons j l ih =>
    rw [collect_cons,collect_cons,ih]
    funext i
    rw [Pi.add_apply,Pi.add_apply,mul_add]

theorem Charges.collect (l : List I)
    (cv : ∀ x ∈ D, ∃ j ∈ l, x ∈ A j)
    (h : ∀ j ∈ l, Charges (A j) (m j)) : Charges D (Tiny.collect l m) :=
  fun i => Major.list (S := A) (c := fun j => m j i) l (fun j hj => h j hj i) cv

theorem Rating.collect {f : Table → ℝ} {p u : Axis → ℝ} (l : List I)
    (cv : ∀ x ∈ D, ∃ j ∈ l, x ∈ A j)
    (h : ∀ j ∈ l, Rating (A j) f u p (m j)) : Rating D f u p (Tiny.collect l m) := by
  suffices g : Rating {x | ∃ j ∈ l, x ∈ A j} f u p (Tiny.collect l m) from
    g.restrict fun x => cv x
  clear cv
  induction l with
  | nil =>
    intro q _
    simp only [Tiny.collect,List.map_nil,List.sum_nil,allowance,zero_div,zero_mul,sum_const_zero]
    exact Major.none (by simp)
  | cons j l ih =>
    rw [collect_cons]
    refine (h j (List.mem_cons_self ..)).pair
      (ih fun k hk => h k (List.mem_cons_of_mem _ hk)) ?_
    rintro x ⟨k,hk,hx⟩
    rcases List.mem_cons.mp hk with e|e
    · exact Or.inl (e ▸ hx)
    · exact Or.inr ⟨k,e,hx⟩

end Collection

/-- A finite list of normalized strips. Geometric coverage is a
separate obligation from each price comparison. -/
structure Sweep (I : Type) where
  nodes : List I
  line : I → Lane

namespace Sweep
variable {I : Type} (S : Sweep I) {D E : Set Table} {f : Table → ℝ}
    {c t : ℝ} {p v u : Axis → ℝ} {z : I → ℝ}

def Covers (D : Set Table) (f : Table → ℝ) (c : ℝ) :=
  ∀ x ∈ D, ∃ j ∈ S.nodes, x ∈ (S.line j).sites f c

def force (v : Axis → ℝ) :=
  collect S.nodes (fun j => (S.line j).vector ((S.line j).force v))
def step (v : Axis → ℝ) :=
  collect S.nodes (fun j => (S.line j).vector ((S.line j).width v))
def estimate (p : Axis → ℝ) (z : I → ℝ) :=
  collect S.nodes (fun j => (S.line j).portion p (z j))

variable {S} (cover : S.Covers D f c)
include cover

theorem Covers.nn (hc : 0 ≤ c) (x : Table) (hx : x ∈ D) : 0 ≤ f x := by
  obtain ⟨j,_,h⟩ := cover x hx
  exact (S.line j).net_nn hc h

theorem Covers.restrict (sub : E ⊆ D) :
    ∀ x ∈ E, ∃ j ∈ S.nodes, x ∈ E ∩ (S.line j).sites f c := by
  intro x hx
  obtain ⟨j,hj,h⟩ := cover x (sub hx)
  exact ⟨j,hj,hx,h⟩

theorem Covers.force (sub : E ⊆ D) (hc : 0 ≤ c) (ht : c ≤ t)
    (hv : ∀ i, 0 ≤ v i) (active : ∀ x ∈ E, f x ≤ t*bill mark v x) :
    Charges E (fun i => t*S.force v i) := by
  unfold Sweep.force
  rw [← collect_scale]
  exact Charges.collect _ (cover.restrict sub) (fun j _ =>
    (S.line j).charges_force Set.inter_subset_right hc ht hv fun x hx => active x hx.1)

theorem Covers.step (sub : E ⊆ D) (hc : 0 < c)
    (hv : ∀ i, 0 ≤ v i) (active : ∀ x ∈ E, f x ≤ c*bill mark v x) :
    Charges E (fun i => c*S.step v i) := by
  unfold Sweep.step
  rw [← collect_scale]
  exact Charges.collect _ (cover.restrict sub) (fun j _ =>
    (S.line j).charges_width Set.inter_subset_right hc hv fun x hx => active x hx.1)

theorem Covers.rating (sub : E ⊆ D) (hc : 0 < c)
    (hv : ∀ i, 0 ≤ v i) (active : ∀ x ∈ E, f x ≤ c*bill mark v x)
    (hp : ∀ i, 0 < p i)
    (permit : ∀ j ∈ S.nodes, (S.line j).Permit u ((S.line j).width v) (z j)) :
    Rating E f (fun i => c*u i) p (S.estimate p z) := by
  refine Rating.collect _ (cover.restrict sub) fun j hj => ?_
  exact (S.line j).rating Set.inter_subset_right
    ((S.line j).cap_width Set.inter_subset_right hc hv (fun x hx => active x hx.1))
    hc hp ((S.line j).width_nn v) (permit _ hj)

end Sweep

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

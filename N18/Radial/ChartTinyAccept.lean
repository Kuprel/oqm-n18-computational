import N18.Radial.ChartTinyBatch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

def lump (ps : List Vector) : Vector := cache fun i => (ps.map (fun p => p i)).sum

def sumWeights (p : Vector) (vs : List Batch) := lump (vs.map fun v => Pole.weights p v.2)

def acceptable (U : Cells) (p : Vector) (vs : List Batch) :=
  let r := sumWeights p vs
  let w := prices U r
  vs.all (fun v => verify p (Pole.weights p v.2) v.2) &&
    (List.finRange 22).all (fun i => decide (0 < p i ∧ 0 < r i ∧ w i ≤ p i))

def accept (U : Cells) (n : ℕ) (p : Vector) (vs : List Batch) :=
  acceptable U p (peel U n vs)

variable {S : Ring → Strip} {A : Set Table} {d : Table → ℝ} {vs : List Batch}
  {K : Rates} {U : Cells} {p : Vector}

theorem Survey.tests (g : Survey S A d vs)
    (v : acceptable U p vs = true) (k : Axis) (a : ℝ) :
    Major (area S vs) (bonus p d k a) (Pole.spread (sumWeights p vs) k * a^2 / 2) := by
  let D := fun b : Batch => field (S b.1) b.2
  have hv := (Bool.and_eq_true ..).mp v
  have h := Major.list (A := area S vs) (S := D)
    (c := fun b => Pole.spread (Pole.weights p b.2) k * a^2 / 2) vs
    (fun b hb => Cap.tests (g.good b hb) (List.all_eq_true.mp hv.1 b hb) k a) (fun _ h => h)
  refine h.widen (le_of_eq ?_)
  simp only [Pole.spread,sumWeights,lump,cache_eq,Rat.cast_list_sum,List.map_map,Function.comp_def]
  clear g h v hv
  induction vs with
  | nil => simp
  | cons b vs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,add_div,ih]

theorem Survey.close (g : Survey S A d vs)
    (ha : Obstruction K d A) (hu : symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits U K)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (hn : ∀ᵐ x ∂tableLaw.restrict A, 0 ≤ d x)
    (v : acceptable U p vs = true) : False := by
  let r := sumWeights p vs
  have hv (i : KeyId) : 0 < p i ∧ 0 < r i ∧ prices U r i ≤ p i :=
    of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true ..).mp v).2 i (List.mem_finRange i))
  have hp (i : Axis) : 0 < Pole.flat p i := by rw [Pole.flat]; exact_mod_cast (hv i.1).1
  have hr (i : Axis) : 0 < Pole.spread r i :=
    mul_pos (mean_pos _) (by exact_mod_cast (hv i.1).2.1)
  have hrow (i : Axis) : quote K (Pole.spread r) i ≤ Pole.flat p i := by
    refine (Pole.row h r i).trans ?_
    rw [Pole.flat,Pole.flat]
    exact_mod_cast (hv i.1).2.2
  refine paired ha hu hk hs hp hr hrow g.bound (cost_int hp hd hi) hi
    (hn.mono (fun x hx => cost_sum p x hx)) ?_
  intro i a _ _
  have f := (mid_int i).const_mul a
  have j := cost_int hp hd hi i
  have b := (g.tests v i a).integral (f.sub j).integrableOn g.site
  unfold bonus at b
  rw [integral_sub f.integrableOn j.integrableOn,integral_const_mul,mid_total] at b
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp b

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

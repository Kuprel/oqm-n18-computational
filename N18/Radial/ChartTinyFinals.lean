import N18.Radial.ChartTinyGarage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


def plan (es : List Block) := arrange (es.map Block.e)
def weights (c : Vector) (es : List Block) : Vector :=
  let js := plan es
  cache fun i => ask i (c i) 0 0 js

def verify (c : Vector) (es : List Block) :=
  let js := plan es
  let r := weights c es
  run 0 js && (List.finRange 22).all fun i =>
    decide (0 < r i) && inspect i (c i) (r i) 0 0 js

def total (c : Vector) (vs : List Batch) : Vector := Cap.lump (vs.map fun v => weights c v.2)
def amounts (c p : Vector) (vs : List Batch) : Vector :=
  let w := total c vs
  cache fun i => p i * w i

def finish (U : Cells) (p c : Vector) (vs : List Batch) :=
  let r := amounts c p vs
  let f := prices U r
  vs.all (fun v => verify c v.2) &&
    (List.finRange 22).all fun i => decide (0 < p i ∧ 0 < r i ∧ f i ≤ p i)

variable {S : Ring → Strip} {A : Set Table} {d : Table → ℝ} {vs : List Batch}
  {K : Rates} {U : Cells} {p c : Vector}

theorem field_ok {es : List Block} {T : Strip} (g : ∀ e ∈ es, e.Good T d)
    (h : verify c es = true) (k : Axis) (a : ℝ) :
    Allows (field T es) d k a (Pole.spread c k) (Pole.spread (weights c es) k) := by
  obtain ⟨hr,hv⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨hp,hi⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp hv k.1 (List.mem_finRange _))
  have hg (j : Pass) (hj : j ∈ plan es) : Holds T d j.e := by
    have he := List.mem_map_of_mem (f := Pass.e) hj
    rw [plan,arranged] at he
    obtain ⟨E,hE,e⟩ := List.mem_map.mp he
    rw [← e]
    exact ⟨E.peak,g E hE⟩
  have e : field T es ⊆ Cap.group T (plan es) := by
    rintro x ⟨E,hE,hx⟩
    have hE' : E.e ∈ (plan es).map Pass.e := by
      rw [plan,arranged]
      exact List.mem_map_of_mem hE
    obtain ⟨j,hj,e⟩ := List.mem_map.mp hE'
    exact ⟨j,hj,e.symm ▸ hx⟩
  obtain ⟨z,hz,v⟩ := permits k a (of_decide_eq_true hp) hr hi hg
  exact ⟨z,hz,v.restrict e⟩

theorem aggregate (g : ∀ v ∈ vs, ∀ E ∈ v.2, E.Good (S v.1) d)
    (h : vs.all (fun v => verify c v.2) = true) (k : Axis) (a : ℝ) :
    Allows (area S vs) d k a (Pole.spread c k) (Pole.spread (total c vs) k) := by
  induction vs with
  | nil =>
    refine ⟨a,le_rfl,?_⟩
    simp [area,Pole.spread,total,Cap.lump,cache_eq,Major.empty]
  | cons v vs ih =>
    obtain ⟨e,h⟩ := (Bool.and_eq_true ..).mp h
    have f := field_ok (g v (List.mem_cons_self ..)) e k a
    have u := ih (fun E hE => g E (List.mem_cons_of_mem _ hE)) h
    have eq : Pole.spread (total c (v::vs)) k =
        Pole.spread (weights c v.2) k + Pole.spread (total c vs) k := by
      simp [Pole.spread,total,Cap.lump,cache_eq,mul_add]
    rw [eq]
    refine f.pair u ?_
    rintro x ⟨b,hb,hx⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Or.inl hx
    exact Or.inr ⟨b,hb,hx⟩

theorem amount_eq (c p : Vector) (vs : List Batch) (i : Axis) :
    Pole.spread (amounts c p vs) i = Pole.flat p i * Pole.spread (total c vs) i := by
  rw [Pole.spread,amounts,cache_eq,Rat.cast_mul,Pole.flat,Pole.spread]
  ring

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

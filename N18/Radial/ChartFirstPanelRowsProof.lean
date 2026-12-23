import N18.Radial.ChartFirstPanelRows
import N18.Radial.ChartFirstBoltFieldProof
import N18.Radial.ChartFirstAnisoCachedProof

namespace N18.Radial.Fast.Refine.Panel

open N18.Interpolation.LabelLaw.Ball.Chart.Series

variable {r : Fin 13 → ℕ} {k : ℕ} {P : Type}

theorem neighbors (c : ℕ) (cs : List ℕ) :
    (List.finRange cs.length).map (neighbor c cs) = edges c cs := by
  rw [← List.ofFn_eq_map]
  induction cs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    change List.ofFn (n:=xs.length+1) (neighbor c (x::xs)) = _
    rw [List.ofFn_succ,edges]
    exact congrArg (List.cons (c,x)) (ih x)

def strip (f : ℕ → ℕ → Signed r k) (b : Side) (t : ℕ) : PairField r k :=
  ⟨f b.2 t,f b.1 t⟩

theorem collectRows_eq (f : ℕ → ℕ → Signed r k) (c : ℕ) (cs : List ℕ) (t : ℕ)
    (ts : List ℕ) (prepare : Side → P) (check : Check r k P) :
    collectRows f c cs t ts prepare check =
      (edges t ts).all (fun h => (edges c cs).all fun b =>
        check (prepare b) b h (merge (strip f b h.1) (strip f b h.2))) := by
  unfold collectRows
  induction ts generalizing t with
  | nil => rfl
  | cons y ys ih =>
    rw [walkRows,edges,List.all_cons,ih]
    congr 1
    rw [← neighbors,List.all_map]
    simp only [Function.comp_def,pair,cache_ok,strip,neighbor]

variable (D : Board r k) (I : Input) (J : Edges.Store) (code : ℕ → Word)

def ends (b : Side) (i : Bool) := code (if i then b.2 else b.1)

theorem strip_eq (b : Side) (t : ℕ) :
    strip (fun x y => ShortProduct.Bolt.field D I (code x) (code y) J) b t =
      line D I J (ends code b) (code t) := by
  rw [← ShortProduct.Bolt.line_eq]
  rfl

theorem batch_eq (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : Check r k P) :
    batch D I J code c cs t ts prepare check =
      (edges t ts).all (fun h => (edges c cs).all fun b =>
        check (prepare b) b h (merge (line D I J (ends code b) (code h.1))
          (line D I J (ends code b) (code h.2)))) := by
  simp only [batch,collectRows_eq,strip_eq]

end N18.Radial.Fast.Refine.Panel

import N18.Radial.ChartMidDispatchPatchMarket

namespace N18.Radial.Fast.Refine.Turn

open Panel
open N18.Interpolation.LabelLaw.Ball.Chart.Series (edges)
open N18.Interpolation.LabelLaw.Ball.Chart.First.Slices.Patch (market)

variable {r : Fin 13 → ℕ} {k u n : ℕ} {P : Type}

/-- Each row stores the bias chords across all coarse cells.
The next tilt strip reuses the final row of the preceding strip. -/
def walk (m : ℕ) (row : ℕ → Cache u (Cache n (Signed r k)))
    (price : Cache u (Cache n (Side × P))) (check : Check r k P)
    (t : ℕ) (X : Cache u (Cache n (Signed r k))) : List ℕ → Bool
  | [] => true
  | y::ys =>
    let Y := row y
    (List.finRange u).all (fun i =>
      let a := X.get i
      let b := Y.get i
      let z := price.get i
      (List.finRange n).all (fun j =>
        let p := z.get j
        (List.range m).all (fun h =>
          check p.2 p.1 (t,y) (chord h m (a.get j) (b.get j))))) &&
      walk m row price check y Y ys

def strips (n : ℕ) (f : ℕ → ℕ → Signed r k) (c : ℕ) (cs : List ℕ) (y : ℕ) :
    Cache cs.length (Cache n (Signed r k)) :=
  let xs := cache fun j => f ((c::cs).get j) y
  cache fun i =>
    let x := pair xs i
    cache fun j => chord j n x.f x.t

@[noinline] def panels (n m : ℕ) (f : ℕ → ℕ → Signed r k)
    (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : Check r k P) :=
  let data := cache fun i =>
    let b := neighbor c cs i
    cache fun j : Fin n =>
      let v := market b j n
      (v,prepare v)
  let row := strips n f c cs
  walk m row data check t (row t) ts

theorem panels_eq (n m : ℕ) (f : ℕ → ℕ → Signed r k)
    (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : Check r k P) :
    panels n m f c cs t ts prepare check =
      (edges t ts).all (fun h => (edges c cs).all (fun b =>
        (List.finRange n).all (fun j =>
          let v := market b j n
          (List.range m).all (fun l =>
            check (prepare v) v h (segmentC j n l m (strip f b h.1) (strip f b h.2)))))) := by
  unfold panels
  induction ts generalizing t with
  | nil => rfl
  | cons y ys ih =>
    rw [walk,edges,List.all_cons,ih]
    congr 1
    rw [← neighbors,List.all_map]
    simp only [Function.comp_def,pair,cache_ok,strip,neighbor,segmentC,strips]

end N18.Radial.Fast.Refine.Turn

import N18.Radial.ChartMidDispatchPatchPanel

namespace N18.Radial.Fast.Refine.Turn.Ribbons

open Panel
open N18.Interpolation.LabelLaw.Ball.Chart.Series (edges)
open N18.Interpolation.LabelLaw.Ball.Chart.First.Slices.Patch (market)

abbrev PairCheck (r : Fin 13 → ℕ) (k : ℕ) (P : Type) :=
  P → Side → Side → Signed r k → Signed r k → Bool

variable {r : Fin 13 → ℕ} {k u n : ℕ} {P : Type}

/-- Each row stores the bias chords across all coarse cells.
The next tilt strip reuses the final row of the preceding strip. -/
def walk (row : ℕ → Cache u (Cache n (Signed r k)))
    (price : Cache u (Cache n (Side × P))) (check : PairCheck r k P)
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
        check p.2 p.1 (t,y) (a.get j) (b.get j))) &&
      walk row price check y Y ys

@[noinline] def panels (n : ℕ) (f : ℕ → ℕ → Signed r k)
    (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : PairCheck r k P) :=
  let data := cache fun i =>
    let b := neighbor c cs i
    cache fun j : Fin n =>
      let v := market b j n
      (v,prepare v)
  let row := strips n f c cs
  walk row data check t (row t) ts

theorem panels_eq (n : ℕ) (f : ℕ → ℕ → Signed r k)
    (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : PairCheck r k P) :
    panels n f c cs t ts prepare check =
      (edges t ts).all (fun h => (edges c cs).all (fun b =>
        (List.finRange n).all (fun j =>
          let v := market b j n
          let a := strip f b h.1
          let d := strip f b h.2
          check (prepare v) v h (chord j n a.f a.t) (chord j n d.f d.t)))) := by
  unfold panels
  induction ts generalizing t with
  | nil => rfl
  | cons y ys ih =>
    rw [walk,edges,List.all_cons,ih]
    congr 1
    rw [← neighbors,List.all_map]
    simp only [Function.comp_def,pair,cache_ok,strip,neighbor,strips]

def partition (n : ℕ) (D : Board r k) (I : Input) (J : Edges.Store)
    (code : ℕ → Word) (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : PairCheck r k P) :=
  let z := ShortProduct.Joint.load (I.sweeps.get 0).source J
  let w := ShortProduct.Rack.prepare (ShortProduct.Couplet.prepare z)
  panels n (fun x y => ShortProduct.ShortLaurel.field D I (code x) (code y) w)
    c cs t ts prepare check

theorem partition_eq (n : ℕ) (D : Board r k) (I : Input) (J : Edges.Store)
    (code : ℕ → Word) (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : PairCheck r k P)
    (h : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source) :
    partition n D I J code c cs t ts prepare check =
      panels n (fun x y => ShortProduct.JetCache.field D I (code x) (code y) J)
        c cs t ts prepare check := by
  simp only [partition,ShortProduct.ShortLaurel.field_eq,ShortProduct.Laurel.field_eq,
    ShortProduct.Trunk.field_eq,ShortProduct.Radical.field_eq,ShortProduct.Joint.field_eq _ _ _ _ _ h]

def side (D : Board r k) (I : Input) (J : Edges.Store) (code : ℕ → Word)
    (b : Side) (t j n : ℕ) :=
  let x := Panel.line D I J (Panel.ends code b) (code t)
  chord j n x.f x.t

theorem pass {c n t j : ℕ} {cs ts : List ℕ} {b h : Side}
    (D : Board r k) (I : Input) (J : Edges.Store) (code : ℕ → Word)
    (prepare : Side → P) (check : PairCheck r k P)
    (hb : b ∈ edges c cs) (ht : h ∈ edges t ts) (hj : j < n)
    (ok : panels n (fun x y => ShortProduct.JetCache.field D I (code x) (code y) J)
      c cs t ts prepare check = true) :
    check (prepare (market b j n)) (market b j n) h
      (side D I J code b h.1 j n) (side D I J code b h.2 j n) = true := by
  rw [panels_eq] at ok
  have a := List.all_eq_true.mp (List.all_eq_true.mp ok h ht) b hb
  have d := List.all_eq_true.mp a ⟨j,hj⟩ (List.mem_finRange _)
  simpa only [side,jet_strip] using d

end N18.Radial.Fast.Refine.Turn.Ribbons

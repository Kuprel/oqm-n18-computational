import N18.Radial.ChartMidDispatchPatchWalk

namespace N18.Radial.Fast.Refine.Turn

open Panel
open N18.Interpolation.LabelLaw.Ball.Chart.Series (edges)
open N18.Interpolation.LabelLaw.Ball.Chart.First.Slices.Patch (market)

variable {r : Fin 13 → ℕ} {k : ℕ} {P : Type}

def partition (n m : ℕ) (D : Board r k) (I : Input) (J : Edges.Store)
    (code : ℕ → Word) (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : Check r k P) :=
  let z := ShortProduct.Joint.load (I.sweeps.get 0).source J
  let w := ShortProduct.Rack.prepare (ShortProduct.Couplet.prepare z)
  panels n m (fun x y => ShortProduct.ShortLaurel.field D I (code x) (code y) w)
    c cs t ts prepare check

theorem partition_eq (n m : ℕ) (D : Board r k) (I : Input) (J : Edges.Store)
    (code : ℕ → Word) (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : Check r k P)
    (h : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source) :
    partition n m D I J code c cs t ts prepare check =
      panels n m (fun x y => ShortProduct.JetCache.field D I (code x) (code y) J)
        c cs t ts prepare check := by
  simp only [partition,ShortProduct.ShortLaurel.field_eq,ShortProduct.Laurel.field_eq,
    ShortProduct.Trunk.field_eq,ShortProduct.Radical.field_eq,ShortProduct.Joint.field_eq _ _ _ _ _ h]

theorem pass {c n m t j l : ℕ} {cs ts : List ℕ} {b h : Side}
    (D : Board r k) (I : Input) (J : Edges.Store) (code : ℕ → Word)
    (prepare : Side → P) (check : Check r k P)
    (hb : b ∈ edges c cs) (ht : h ∈ edges t ts) (hj : j < n) (hl : l < m)
    (ok : panels n m (fun x y => ShortProduct.JetCache.field D I (code x) (code y) J)
      c cs t ts prepare check = true) :
    check (prepare (market b j n)) (market b j n) h
      (segmentC j n l m (Panel.line D I J (Panel.ends code b) (code h.1))
        (Panel.line D I J (Panel.ends code b) (code h.2))) = true := by
  rw [panels_eq] at ok
  have a := List.all_eq_true.mp (List.all_eq_true.mp ok h ht) b hb
  have d := List.all_eq_true.mp a ⟨j,hj⟩ (List.mem_finRange _)
  have e := List.all_eq_true.mp d l (List.mem_range.mpr hl)
  simpa only [jet_strip] using e

end N18.Radial.Fast.Refine.Turn

import N18.Radial.ChartFirstCutChord

namespace N18.Radial.Fast.Refine.Cuts
open Panel N18.Interpolation.LabelLaw.Ball.Chart.Series

variable {r : Fin 13 → ℕ} {k : ℕ} {P : Type} (den : ℕ)

theorem collectRows_eq (f : ℕ → ℕ → Signed r k) (c : ℕ) (cs : List ℕ) (t : ℕ)
    (ts : List ℕ) (prepare : Panel.Side → P) (check : Check r k P) :
    collectRows den f c cs t ts prepare check =
      (edges t ts).all (fun h => (edges c cs).all fun b =>
        (List.range den).all (fun piece =>
          check (prepare b) b h (combine piece den (strip f b h.1) (strip f b h.2)))) := by
  unfold collectRows
  induction ts generalizing t with
  | nil => rfl
  | cons y ys ih =>
    rw [walkRows,edges,List.all_cons,ih]
    congr 1
    rw [← neighbors,List.all_map]
    simp only [Function.comp_def,pair,cache_ok,strip,neighbor]

variable (D : Board r k) (I : Input) (J : Edges.Store) (code : ℕ → Word)

theorem batch_pass {c : ℕ} {cs : List ℕ} {t : ℕ} {ts : List ℕ}
    {prepare : Panel.Side → P} {check : Check r k P} {b h : Panel.Side} {piece : ℕ}
    (hb : b ∈ edges c cs) (ht : h ∈ edges t ts) (hp : piece < den)
    (pass : batch den D I J code c cs t ts prepare check = true) :
    check (prepare b) b h (combine piece den
      (Panel.line D I J (Panel.ends code b) (code h.1))
      (Panel.line D I J (Panel.ends code b) (code h.2))) = true := by
  rw [batch,collectRows_eq] at pass
  have a := List.all_eq_true.mp (List.all_eq_true.mp pass h ht) b hb
  have e := List.all_eq_true.mp a piece (List.mem_range.mpr hp)
  simpa only [jet_strip] using e

end N18.Radial.Fast.Refine.Cuts

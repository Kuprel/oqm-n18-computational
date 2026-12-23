import N18.Majority.Spend
/-!
# The large-cut inequality for the two distinct grids
-/
noncomputable section
namespace N18.Majority
open Harmonic (Tilt H U M)

def northern (f : Model) (g : Spec) (t : Tilt) :=
  g.ns.map (northRow f t (g.north.map mkNode))

def partners (p : Vertex) (g : Spec) (t : Tilt) :=
  g.ts.flatMap fun z =>
    five p.law (p.tops z) (g.eps*1000000) t (g.south.map mkNode).toArray z

theorem north_eq {n : ℕ} (f : Model) (g : Spec) (t : Tilt) (w : Quote)
    (u : Volume (n+1)) :
    payNorth f g t w u =
      bookRows false (kernels false f g.delta) w u (northern f g t) := by
  simp only [payNorth,bookRows,northern,List.foldl_map]

theorem south_eq {n : ℕ} (p : Vertex) (g : Spec) (t : Tilt) (w : Quote)
    (u : Volume (n+1)) :
    paySouth p g t w u =
      bookRows true (kernels true p.law g.delta) w u (partners p g t) := by
  simp only [paySouth,bookRows,partners,List.foldl_flatMap]

structure Matches (p : Vertex) (g : Spec) (t : Tilt) (x y : List Strip) : Prop where
  safeN : Safe x
  safeF : Safe y
  north : northern p.law g t = x.map Strip.row
  south : partners p g t = y.map Strip.row

def main (f : Model) (m n : Vec) := joint (f.full false) m m + joint (f.full true) m n

def remaining (f : Model) (x y : List Strip) :=
  main f (mass x) (mass y) - main f (inside x) (inside y)

variable {p : Vertex} {g : Spec} {t : Tilt} {hs : Witness} {x y : List Strip}

theorem matches_levels (h : Matches p g t x y) (ok : accept p g t hs = true) :
    shifted false x + shifted true y ≤
      (∑ i, outside x i) + pairing (benefit p.law (prob g.delta) (percent hs.incl)) (outside x) +
      Pair.outside (augmented p.law (percent hs.incl)) (mass x) (mass x) (outside x) (outside x) +
      Pair.outside (coeff (p.law.mat true)) (mass x) (mass y) (outside x) (outside y) := by
  let a := payNorth p.law g t hs.tag hs.data
  let r := limits (trans (cells (matS p.law))) (scan (running a.book))
  let b := paySouth p g t hs.tag r
  simp only [accept,inspectRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ht,hp⟩,ha⟩,hb⟩,hc⟩,_⟩ := ok
  refine main_pay hs.data a.book b.book ht hp
    (fun k i => indices_all (List.all_eq_true.mp hc k (List.mem_finRange k)) i) ?_ ?_
  · change a.ok = true at ha
    dsimp only [a] at ha ⊢
    rw [north_eq,h.north] at ha ⊢
    exact pay_all _ _ _ _ h.safeN ha
  · change b.ok = true at hb
    dsimp only [b] at hb ⊢
    rw [south_eq,h.south] at hb ⊢
    exact pay_all _ _ _ _ h.safeF hb

theorem large_bound (h : Matches p g t x y) (ok : accept p g t hs = true)
    (unit : pairing rho (mass x) = 1) (ha : pairing rho (outside x) ≤ 1-prob g.delta) :
    due x + due y ≤ remaining p.law x y := by
  have hp : hs.incl ≤ 100 := by
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1.1.2
  have h₁ := matches_levels h ok
  rw [shifted_north h.safeN,shifted_south] at h₁
  have hn : 0 ≤ pairing rho (outside x) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (rho_nn i) (outside_nn h.safeN _)
  have h₂ := restore p.law (percent_le hp) unit hn ha
  simp only [outside_inside] at h₁ h₂
  simp only [remaining,main,inside,Model.full,Bool.false_eq_true,↓reduceIte]
  linarith only [h₁,h₂]

#print axioms large_bound
end N18.Majority

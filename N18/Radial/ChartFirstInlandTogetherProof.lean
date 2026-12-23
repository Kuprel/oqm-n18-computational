import N18.Radial.ChartFirstInlandTogether
import N18.Radial.ChartMidShortHornerProof

namespace N18.Radial.Fast.ShortProduct.Together

set_option maxHeartbeats 1300000

private theorem hit {x : Word} (h : Fused.fixed x = true) {xs : List Word}
    {a : Word} (e : Compact.loop x.lo x.hi 0 0 xs.reverse = some a) :
    Fused.eval x xs = a := by
  have r := Compact.loop_ok x _ _ _ _ e
  rw [← Borrow.eval_eq,← Horner.eval_eq,Horner.eval,if_pos h]
  exact r

theorem terms_eq (x : Word) (p : Couplet.Chain) (xs ys : List Word)
    (hp : Couplet.pack xs.reverse ys.reverse = some p) :
    terms x p xs ys = (Fused.eval x xs,Fused.eval x ys) := by
  rw [terms]
  by_cases h : Fused.fixed x = true
  · rw [if_pos h,ShortHorner.run_eq,Stem.run_eq p x h]
    cases e : Couplet.run p x with
    | none => rfl
    | some z =>
      obtain ⟨a,b⟩ := z
      obtain ⟨u,v⟩ := Couplet.run_ok p x a b _ _ hp e
      rw [hit h u,hit h v]
  rw [if_neg h]

theorem run_eq (x y : Tree) (d : Route) :
    run (make x y) d = (Fused.run x d,Fused.run y d) := by
  induction x generalizing y d with
  | leaf a xs =>
    cases y with
    | leaf b ys =>
      cases hp : Couplet.pack xs.reverse ys.reverse with
      | none => simp only [make,hp,run]
      | some p => simp only [make,hp,run,terms_eq _ _ _ _ hp,Fused.run]
    | node => rfl
  | node a l r hl hr =>
    cases y with
    | leaf => rfl
    | node b m n =>
      cases d <;> simp only [make,run,Fused.run,hl,hr,hull]

theorem query_eq (p q : Table) (d : Scan) :
    query (shelf p q) d = (Fused.query p d,Fused.query q d) := by
  cases d <;> simp only [query,shelf,Fused.query,negative,Fused.negative,hull,run_eq]

end N18.Radial.Fast.ShortProduct.Together

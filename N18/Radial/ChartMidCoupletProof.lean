import N18.Radial.ChartMidCouplet
import N18.Radial.ChartMidStreamProof

namespace N18.Radial.Fast.ShortProduct.Couplet

theorem success {α : Type} {b : Bool} {v : Option α} {out : α}
    (h : (if b then v else none) = some out) : b = true ∧ v = some out := by
  cases b <;> simp_all

theorem loop_ok (u v a b c d : Int64) (xs ys : List Word) (q : Chain) (x y : Word)
    (e : encode xs ys = some q) (h : loop u v a b c d q = some (x,y)) :
    Compact.loop u v a b xs = some x ∧ Compact.loop u v c d ys = some y := by
  induction xs generalizing ys q a b c d with
  | nil =>
    cases ys with
    | nil =>
      obtain rfl := Option.some.inj e
      exact And.intro (congrArg (Option.map Prod.fst) h) (congrArg (Option.map Prod.snd) h)
    | cons => cases e
  | cons m ms ih =>
    cases ys with
    | nil => cases e
    | cons n ns =>
      rw [encode] at e
      split at e
      · rename_i valid
        cases hk : encode ms ns with
        | none => simp [hk] at e
        | some t =>
          simp only [hk,Option.map_some,Option.some.injEq] at e
          subst q
          rw [loop] at h
          split at h
          · rename_i small
            dsimp only at h
            obtain ⟨lights,h⟩ := success h
            · obtain ⟨hm,hn⟩ := Bool.and_eq_true_iff.mp valid
              obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp small
              obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp lights
              simp only [Compact.loop,hm,hn,ha,hc,Bool.true_and,if_true,h₁,h₂]
              exact ih _ _ _ _ _ _ hk h
          · cases h
      · cases e

theorem zero (u v : Int64) (n : ℕ) (xs : List Word) :
    Compact.loop u v 0 0 (List.replicate n Word.zero ++ xs) =
      Compact.loop u v 0 0 xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Compact.loop]
    have h : ∀ t, Lanes.floor t 0 = 0 := by
      intro t
      simp [Lanes.floor,Lanes.low24,Lanes.high24]
    simp only [show Compact.acceptable 0 0 = true by rfl,if_true,h,Int64.neg_zero,
      show Bolt.usable Word.zero = true by rfl,show Bolt.light 0 = true by rfl,
      Bool.and_self,Int64.add_zero]
    exact ih

theorem run_ok (p : Chain) (w x y : Word) (xs ys : List Word)
    (hp : pack xs ys = some p) (h : run p w = some (x,y)) :
    Compact.loop w.lo w.hi 0 0 xs = some x ∧ Compact.loop w.lo w.hi 0 0 ys = some y := by
  have z := loop_ok w.lo w.hi 0 0 0 0 _ _ p x y hp h
  simpa only [pad,zero] using z

end N18.Radial.Fast.ShortProduct.Couplet

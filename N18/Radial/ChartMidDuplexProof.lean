import N18.Radial.ChartMidDuplex
import N18.Radial.ChartMidCoupletProof

namespace N18.Radial.Fast.ShortProduct.Couplet

open DirectPath (Signs Leaves Leaf)

theorem component_book (a : Horner.Map) (neg : Bool) :
    component (book a) neg = zip (component a.first neg) (component a.next neg) := by
  cases neg <;> rfl

theorem query_hit (t : Table) (z : Signs Leaves) (neg : Bool) (r : Thunk Route)
    (e : Leaf) (hk : e.key < 2048) (hf : Fused.fixed e.point = true)
    (xs : List Word) (x : Word)
    (h : (component z neg).get ⟨e.key,hk⟩ = some xs)
    (hr : Compact.loop e.point.lo e.point.hi 0 0 xs = some x) :
    Shortcuts.query t z neg r (some e) = orient neg t x := by
  change Compact.loop e.point.lo e.point.hi (0:UInt64).toInt64 (0:UInt64).toInt64 xs = some x at hr
  cases neg <;>
    simp only [component,Shortcuts.query,orient,if_true,Bool.false_eq_true,if_false,
      Bool.false_and,Bool.true_and] at h ⊢ <;>
    simp only [Shortcuts.atom,DirectPath.leafAt,dif_pos hk,h,hf,if_true,hr]

theorem hit (v : Duo) (a : Horner.Map) (l : Lookup) (neg : Bool) (r : Thunk Route)
    (k : Option Leaf) (x y : Word) (h : attempt (book a) neg k = some (x,y)) :
    Shortcuts.pair v a l neg r k =
      Blend.blend l (orient neg v.base x) (orient neg v.dest y) := by
  cases k with
  | none => cases h
  | some e =>
    rw [attempt] at h
    split at h
    · rename_i hk
      split at h
      · rename_i hf
        rw [component_book,zip,Fast.cache_ok] at h
        cases hp : (component a.first neg).get ⟨e.key,hk⟩ with
        | none => simp [hp] at h
        | some xs =>
          cases hq : (component a.next neg).get ⟨e.key,hk⟩ with
          | none => simp [hp,hq] at h
          | some ys =>
            cases hc : pack xs ys with
            | none => simp [hp,hq,hc] at h
            | some p =>
              simp only [hp,hq,hc] at h
              obtain ⟨u,w⟩ := run_ok p e.point x y xs ys hc h
              simp only [Shortcuts.pair,query_hit _ _ _ _ _ hk hf _ _ hp u,
                query_hit _ _ _ _ _ hk hf _ _ hq w]
      · cases h
    · cases h

theorem pair_eq (v : Duo) (a : Horner.Map) (l : Lookup) (neg : Bool) (r : Thunk Route)
    (k : Option Leaf) : pair v a l neg r k (book a) = Shortcuts.pair v a l neg r k := by
  rw [pair]
  cases h : attempt (book a) neg k with
  | none => rfl
  | some p => exact (hit v a l neg r k p.1 p.2 h).symm

theorem value_eq (l : Lookup) (neg : Bool) (r : Thunk Route) (k : Option Leaf)
    (z u : Word) (s : Joint.Material) :
    value l neg r k z u (openBook s) = Shortcuts.value l neg r k z u s.origin := by
  simp only [value,Shortcuts.value,openBook,pair_eq]

theorem first_eq (l : Lookup) (x z u : Word) (s : Joint.Material) :
    first l x z u (openBook s) = Shortcuts.first l x z u s.origin := by
  rw [first,Shortcuts.first]
  split
  · exact value_eq _ _ _ _ _ _ _
  · split
    · exact value_eq _ _ _ _ _ _ _
    · rfl

end N18.Radial.Fast.ShortProduct.Couplet

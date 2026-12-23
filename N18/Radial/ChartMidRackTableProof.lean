import N18.Radial.ChartMidRackReadProof

namespace N18.Radial.Fast.ShortProduct.Rack

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private def pick (l : Lookup) (k : DirectPath.Junction) (d : Triple Partials) (u : Slot) :=
  if h : k.l < u.n ∧ k.r < u.n then
    let p := u.l.get ⟨k.l,h.1⟩
    let q := u.r.get ⟨k.r,h.2⟩
    if ready p && ready q && good l then collect l p q else d
  else d

private theorem pick_eq (l : Lookup) (k : DirectPath.Junction) (d : Triple Partials)
    (s : Bool) (t : Triple Library) (u : Banks.Slot)
    (he : ∀ (h : k.l < u.n ∧ k.r < u.n),
      Banks.collect s l t (u.l.get ⟨k.l,h.1⟩) (u.r.get ⟨k.r,h.2⟩) = d) :
    pick l k d (slot s t u) = d := by
  by_cases h : k.l < u.n ∧ k.r < u.n
  · rw [pick,dif_pos (show k.l < (slot s t u).n ∧ k.r < (slot s t u).n from h)]
    simp only [slot,cache_ok]
    split
    · next a =>
      simp only [Bool.and_eq_true] at a
      exact (collect_eq s l t _ _ a.1.1 a.1.2 a.2).trans (he h)
    · rfl
  · rw [pick,dif_neg (show ¬(k.l < (slot s t u).n ∧ k.r < (slot s t u).n) from h)]

theorem adjacent_eq (l : Lookup) (s : Bool) (r : Thunk Route)
    (e : Option DirectPath.Junction) (v : Couplet.Catalog) :
    adjacent l s r e (index v) = Shortcuts.adjacent l s r e v.material.around := by
  cases e with
  | none => rfl
  | some k =>
    simp only [adjacent]
    split
    · next hk =>
      change pick l k (Shortcuts.adjacent l s r (some k) v.material.around)
        (((index v).table.get s).get ⟨k.key,hk⟩) = _
      simp only [index,Fast.save2_ok,cache_ok]
      apply pick_eq
      intro h
      simp only [Shortcuts.adjacent,hk,↓reduceDIte]
      rw [dif_pos h]
    · rfl

theorem interval_eq (l : Lookup) (s : Bool) (x : Word) (v : Couplet.Catalog) :
    interval l s x (index v) = Trunk.interval l s x v.material.around := by
  simp only [interval,adjacent_eq,Trunk.interval]

theorem second_eq (l : Lookup) (x : Word) (v : Couplet.Catalog) :
    second l x (index v) = Trunk.second l x v.material.around := by
  simp only [second,Trunk.second]
  split
  · exact interval_eq _ _ _ _
  · split
    · exact interval_eq _ _ _ _
    · rfl

end N18.Radial.Fast.ShortProduct.Rack

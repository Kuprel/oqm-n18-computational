import N18.Radial.ChartMidJetBanksProof

namespace N18.Radial.Fast.ShortProduct.Banks

open Edges DirectPath

theorem pack_l (x : Triple (Octet Segment)) (i : ℕ) (h : i < (pack x).n) :
    (pack x).l.get ⟨i,h⟩ = groupAt x true i := by simp only [pack,cache_ok]

theorem pack_r (x : Triple (Octet Segment)) (i : ℕ) (h : i < (pack x).n) :
    (pack x).r.get ⟨i,h⟩ = groupAt x false i := by simp only [pack,cache_ok]

theorem fast_eq (neg : Bool) {m : Mark} {e : Junction} (r : Route)
    (hq : DirectPath.select 11 m = some e) (l : Lookup) (t : Triple Library) (s : Triple Shelf) :
    fast (prepare t s) l (requestOf neg r m) neg e =
      Fused.sample t s l (requestOf neg r m) := by
  have d : (if neg then (prepare t s).neg else (prepare t s).pos) = catalog neg t s := by
    cases neg <;> rfl
  unfold fast
  simp only [Ramp.sample_eq]
  split
  · rename_i hk
    have eqSlot : (if neg then (prepare t s).neg else (prepare t s).pos).get ⟨e.key,hk⟩ =
        pack (sheets neg e.key t s) := by rw [d]; exact cache_ok _ _
    have slot_ok (u : Slot) (eq : u = pack (sheets neg e.key t s))
        (hw : e.l < u.n ∧ e.r < u.n) :
        collect neg l t (u.l.get ⟨e.l,hw.1⟩) (u.r.get ⟨e.r,hw.2⟩) =
          Fused.sample t s l (requestOf neg r m) := by
      subst u
      rw [pack_l,pack_r]
      exact collect_eq r hq l t s (Nat.zero_lt_of_lt hw.1)
    let u := (if neg then (prepare t s).neg else (prepare t s).pos).get ⟨e.key,hk⟩
    by_cases hw : e.l < u.n ∧ e.r < u.n
    · rw [dif_pos hw]
      exact slot_ok _ eqSlot hw
    · rw [dif_neg hw]
      rfl
  · rfl

theorem sample_eq (t : Triple Library) (s : Triple Shelf) (l : Lookup) (q : Request) :
    sample (prepare t s) l q (hint q) = Fused.sample t s l q := by
  cases q with
  | both =>
    simp only [sample,Ramp.sample_eq]
    rfl
  | left r m =>
    cases h : DirectPath.select 11 m with
    | none =>
      simp only [sample,hint,h,Ramp.sample_eq]
      rfl
    | some e =>
      simp only [sample,hint,h]
      exact fast_eq true r h l t s
  | right r m =>
    cases h : DirectPath.select 11 m with
    | none =>
      simp only [sample,hint,h,Ramp.sample_eq]
      rfl
    | some e =>
      simp only [sample,hint,h]
      exact fast_eq false r h l t s

end N18.Radial.Fast.ShortProduct.Banks

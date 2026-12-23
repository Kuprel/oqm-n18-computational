import N18.Radial.ChartMidJetCompact
import N18.Radial.ChartMidJetTailProof
import N18.Radial.ChartMidJetBlendFieldProof

namespace N18.Radial.Fast.ShortProduct.Compact

open DirectPath

theorem acceptable_eq (lo hi : Int64) : Bolt.nearby ⟨lo,hi,none⟩ = acceptable lo hi := by
  simp only [Bolt.nearby,acceptable,show (none : Option Raw).isNone = true by rfl,
    Bool.true_and]

theorem loop_ok (x : Word) (lo hi : Int64) (p : List Word) (w : Word)
    (h : loop x.lo x.hi lo hi p = some w) : Horner.roll x p lo hi = w := by
  induction p generalizing lo hi with
  | nil => exact Option.some.inj h
  | cons a p ih =>
    by_cases h₁ : acceptable lo hi = true
    · let z := (0:UInt64).toInt64
      let l := Lanes.floor (if z ≤ lo then x.lo else x.hi) lo
      let u := -Lanes.floor (if hi ≤ z then -x.lo else -x.hi) hi
      by_cases h₂ : (Bolt.usable a && (Bolt.light l && Bolt.light u)) = true
      · simp only [l,u,z] at h₂
        simp only [loop,h₁,if_true,h₂] at h
        simp only [Horner.roll,acceptable_eq,h₁,if_true,h₂]
        exact ih _ _ h
      · simp only [l,u,z] at h₂
        simp only [loop,if_pos h₁,if_neg h₂] at h
        cases h
    · simp [loop,h₁] at h

theorem atom_eq (t : Tree) (r : Route) :
    atom (Horner.cells t) t r (locate 11 r) = Borrow.run t r := by
  cases h : locate 11 r with
  | none => rfl
  | some e =>
    by_cases g : e.key < 2048
    · simp only [atom,leafAt,Horner.cells,dif_pos g,cache_ok]
      cases v : leaf 11 e.key t with
      | none => rfl
      | some p =>
        simp only [Option.map_some]
        split
        · rename_i h₁
          cases u : loop e.point.lo e.point.hi (0:UInt64).toInt64 (0:UInt64).toInt64 p.reverse with
          | none => rfl
          | some w =>
            have m := loop_ok e.point _ _ _ _ u
            have q := Horner.eval_eq e.point p
            rw [Horner.eval,if_pos h₁,m] at q
            exact q.trans (atom_ok _ _ _ _ _ h v)
        · rfl
    · simp only [atom,leafAt,dif_neg g]

theorem query_eq (t : Table) (r : Scan) :
    query t (Horner.points t) r (DirectPath.index r) = Borrow.query t r := by
  cases r <;> simp only [query,DirectPath.index,Horner.points,atom_eq,Borrow.query,Borrow.negative]

theorem value_eq (t : Triple Library) (s : Triple Edges.Shelf) (l : Lookup) (z u : Word) :
    value (Horner.prepare t s) l (DirectPath.index l.route) z u = Fused.value t l z u := by
  rw [← Borrow.value_eq]
  simp only [value,Horner.prepare,Horner.pairMap,pair,query_eq,Borrow.value,Borrow.pair,Blend.blend_eq]

end N18.Radial.Fast.ShortProduct.Compact

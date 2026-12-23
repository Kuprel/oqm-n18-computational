import N18.Radial.ChartMidLeafPath
import N18.Radial.ChartMidShortcutProof

namespace N18.Radial.Fast.ShortProduct.Shortcuts

theorem value_eq (l : Lookup) (neg : Bool) (r : Thunk Route) (k : Option DirectPath.Leaf)
    (z u : Word) (a : Horner.Atlas) :
    value l neg r k z u a =
      Compact.value a { l with route := signed neg r.get } k z u := by
  cases neg <;> rfl

theorem direct_eq (l : Lookup) (neg : Bool) (x z u : Word) (a : Horner.Atlas) :
    direct l neg x z u a =
      let v := { l with route := signed neg (Fused.path 11 x) }
      Compact.value a v (DirectPath.index v.route) z u := by
  unfold direct
  rw [point_eq]
  dsimp only
  rw [value_eq]
  cases neg <;> rfl

theorem first_eq (l : Lookup) (x z u : Word) (a : Horner.Atlas) :
    first l x z u a =
      let v := { l with route := Fused.scan x }
      Compact.value a v (DirectPath.index v.route) z u := by
  by_cases h : 0 ≤ x.a
  · simp only [first,Fused.scan,h,if_true,direct_eq]
    rfl
  · by_cases g : x.b ≤ 0
    · simp only [first,Fused.scan,h,if_false,g,if_true,direct_eq]
      rfl
    · simp only [first,Fused.scan,h,if_false,g]

theorem adjacent_eq (l : Lookup) (neg : Bool) (r : Thunk Route) (e : Option DirectPath.Junction)
    (x : Banks.Source) :
    adjacent l neg r e x =
      let v := { l with route := signed neg r.get }
      Banks.sample x v (Edges.request v.route) e := by
  cases neg <;> cases e <;> rfl

theorem interval_eq (l : Lookup) (neg : Bool) (x : Word) (a : Banks.Source) :
    interval l neg x a =
      let v := { l with route := signed neg (Fused.path 11 x) }
      let q := Edges.request v.route
      Banks.sample a v q (DirectPath.hint q) := by
  unfold interval
  rw [edge_eq]
  dsimp only
  rw [adjacent_eq]
  cases neg <;> rfl

theorem second_eq (l : Lookup) (x : Word) (a : Banks.Source) :
    second l x a =
      let v := { l with route := Fused.scan x }
      let q := Edges.request v.route
      Banks.sample a v q (DirectPath.hint q) := by
  by_cases h : 0 ≤ x.a
  · simp only [second,Fused.scan,h,if_true,interval_eq]
    rfl
  · by_cases g : x.b ≤ 0
    · simp only [second,Fused.scan,h,if_false,g,if_true,interval_eq]
      rfl
    · simp only [second,Fused.scan,h,if_false,g]

end N18.Radial.Fast.ShortProduct.Shortcuts

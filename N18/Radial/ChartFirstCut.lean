import N18.Radial.ChartFirstHalves

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Real Mesh Finset Bank Pay Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


variable (T : Tile) (along : Bool) (g : Box.Pair)

theorem cut_partition (x : Table) :
    (onTile T g x ↔ onTile (half T along false) g x ∨ onTile (half T along true) g x) ∧
    ¬(onTile (half T along false) g x ∧ onTile (half T along true) g x) := by
  have ll := T.lat.sub (x:=(T.a+T.b)/2) ⟨by linarith [T.vert], by linarith [T.vert]⟩
  have hs := ll.1.mono
  have ht := ll.2.mono
  have hl : T.d ≤ (T.d+T.e)/2 := by linarith [T.horiz]
  have hr : (T.d+T.e)/2 ≤ T.e := by linarith [T.horiz]
  cases along <;>
    simp only [onTile,Tile.owns,half,lowerEnd,upperEnd,Bool.false_eq_true,if_false,if_true,
      Set.mem_Ioc] <;> grind

theorem value_half (s : Bool) (f : Corners) {x : Table}
    (h : onTile (half T along s) g x) :
    value T g f x = value (half T along s) g (halfSample f along s) x := by
  have a : onTile T g x := (cut_partition T along g x).1.mpr (by cases s <;> tauto)
  rw [value_at _ _ _ a,value_at _ _ _ h,local_half T along s]

theorem split_value (f : Corners) (x : Table) :
    value T g f x =
      value (half T along false) g (halfSample f along false) x +
      value (half T along true) g (halfSample f along true) x := by
  obtain ⟨e,h⟩ := cut_partition T along g x
  by_cases a : onTile (half T along false) g x
  · rw [value_half T along g false f a,value_off _ _ _ (fun b => h ⟨a,b⟩),add_zero]
  rw [value_off _ _ _ a,zero_add]
  by_cases b : onTile (half T along true) g x
  · exact value_half T along g true f b
  rw [value_off _ _ _ b,value_off _ _ _ (show ¬onTile T g x by tauto)]

theorem split_positive (f : Corners) (x : Table) :
    max 0 (value T g f x) =
      max 0 (value (half T along false) g (halfSample f along false) x) +
      max 0 (value (half T along true) g (halfSample f along true) x) := by
  rw [split_value T along g]
  rcases not_and_or.mp (cut_partition T along g x).2 with h|h
  · rw [value_off _ _ _ h,max_self,zero_add,zero_add]
  · rw [value_off _ _ _ h,max_self,add_zero,add_zero]

namespace Plane
variable (P : Plane)

def restrict (P : Plane) (along s : Bool) : Plane :=
  ⟨fun i => halfSample (P.h i) along s,fun b => halfSample (P.v b) along s,
    halfSample P.q along s⟩

theorem split_price (x : Table) :
    P.price T g x =
      (P.restrict along false).price (half T along false) g x +
      (P.restrict along true).price (half T along true) g x := by
  simp only [price,restrict]
  rw [split_positive T along g,split_positive T along g,split_value T along g P.q]
  ring

end Plane

theorem Settles.join {n : ℕ} (P : Plane) {B C D : Book n}
    (h : Settles (half T along false) g (P.restrict along false) B C)
    (k : Settles (half T along true) g (P.restrict along true) C D) :
    Settles T g P B D := by
  intro E
  have e : P.moments T g E =
      (P.restrict along false).moments (half T along false) g E +
      (P.restrict along true).moments (half T along true) g E := by
    funext i
    rw [Pi.add_apply,Plane.moments]
    simp_rw [split_value T along g (P.h i)]
    exact integral_add (value_int _ _ _).integrableOn (value_int _ _ _).integrableOn
  have f : P.revenue T g E =
      (P.restrict along false).revenue (half T along false) g E +
      (P.restrict along true).revenue (half T along true) g E := by
    rw [Plane.revenue]
    simp_rw [Plane.split_price T along g P]
    exact integral_add (Plane.price_int _ _ _).integrableOn (Plane.price_int _ _ _).integrableOn
  rw [e,f]
  exact (h E).add (k E)

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

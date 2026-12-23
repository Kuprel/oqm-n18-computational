import N18.Radial.ChartFirstProcess

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Real Mesh Finset Bank Pay Fast.Refine First


/-- Each cell is allowed to use either its interpolated signed branches
or a second bilinear lower bound valid throughout the cell. -/
def best (T : Tile) (g : Box.Pair) (P : Plane) (D : First.Corners) (x : Table) :=
  max (P.price T g x) (value T g D x - value T g P.q x)

variable (T : Tile) (g : Box.Pair) (P : Plane) (D : First.Corners)

theorem best_int : Integrable (best T g P D) tableLaw :=
  (P.price_int T g).sup ((value_int T g D).sub (value_int T g P.q))

theorem best_off {x : Table} (h : ¬ onTile T g x) : best T g P D x = 0 := by
  simp only [best,Plane.price,value_off _ _ _ h,max_self,zero_add,sub_zero]

theorem split_best (a : Bool) (x : Table) :
    best T g P D x =
      best (half T a false) g (P.restrict a false) (halfSample D a false) x +
      best (half T a true) g (P.restrict a true) (halfSample D a true) x := by
  rw [best,Plane.split_price T a g P,split_value T a g D,split_value T a g P.q]
  rcases not_and_or.mp (cut_partition T a g x).2 with h|h
  · rw [best_off _ _ _ _ h,zero_add]
    have l : (P.restrict a false).price (half T a false) g x = 0 := by
      simp [Plane.price,value_off _ _ _ h]
    rw [l,zero_add,value_off _ _ _ h,zero_add,value_off _ _ _ h,zero_add]
    rfl
  · rw [best_off _ _ _ _ h,add_zero]
    have l : (P.restrict a true).price (half T a true) g x = 0 := by
      simp [Plane.price,value_off _ _ _ h]
    rw [l,add_zero,value_off _ _ _ h,add_zero,value_off _ _ _ h,add_zero]
    rfl

def Paid {n : ℕ} (B C : Book n) :=
  ∀ E : Set Table, Step B C (P.moments T g E) (∫ x in E, best T g P D x ∂tableLaw)

variable {n : ℕ} {B C J : Book n}

theorem paid_of_settles (h : Settles T g P B C) : Paid T g P D B C := by
  intro E
  apply (h E).mono
  exact integral_mono (P.price_int T g).integrableOn (best_int T g P D).integrableOn
    (fun _ => le_max_left _ _)

theorem Paid.join (a : Bool)
    (h : Paid (half T a false) g (P.restrict a false) (halfSample D a false) B C)
    (k : Paid (half T a true) g (P.restrict a true) (halfSample D a true) C J) :
    Paid T g P D B J := by
  intro E
  have e : P.moments T g E =
      (P.restrict a false).moments (half T a false) g E +
      (P.restrict a true).moments (half T a true) g E := by
    funext i
    rw [Pi.add_apply,Plane.moments]
    simp_rw [split_value T a g (P.h i)]
    exact integral_add (value_int _ _ _).integrableOn (value_int _ _ _).integrableOn
  rw [e]
  simp_rw [split_best T g P D a]
  rw [integral_add (best_int _ _ _ _).integrableOn (best_int _ _ _ _).integrableOn]
  exact (h E).add (k E)

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball

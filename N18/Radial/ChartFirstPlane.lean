import N18.Radial.ChartFirstBasis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Real Mesh Finset Bank Pay Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


/-- The signed fields are interpolated separately. The positive parts are
taken after interpolation, which permits different signs on smaller tiles. -/
structure Plane where
  h : Axis → Corners
  v : Bool → Corners
  q : Corners

namespace Plane

variable (P : Plane) (T : Tile) (g : Box.Pair) (E : Set Table)

def price (x : Table) :=
  max 0 (value T g (P.v false) x) + max 0 (value T g (P.v true) x) - value T g P.q x

def moments (i : Axis) := ∫ x in E, value T g (P.h i) x ∂tableLaw

def revenue := ∫ x in E, P.price T g x ∂tableLaw

theorem price_int : Integrable (P.price T g) tableLaw :=
  (((integrable_zero _ _ _).sup (value_int T g (P.v false))).add
    ((integrable_zero _ _ _).sup (value_int T g (P.v true)))).sub (value_int T g P.q)

def minorant (s : Bool → Bool) : Corners := fun u v =>
  (if s false then P.v false u v else 0) + (if s true then P.v true u v else 0) - P.q u v

theorem minorant_le (s : Bool → Bool) (x : Table) :
    value T g (P.minorant s) x ≤ P.price T g x := by
  have e (b : Bool) : (if s b then value T g (P.v b) x else 0) ≤
      max 0 (value T g (P.v b) x) := by
    split
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h := sub_le_sub (add_le_add (e false) (e true)) (le_refl (value T g P.q x))
  unfold price
  apply le_trans _ h
  split_ifs <;> simp only [value,minorant, *, mul_sub,mul_add,sum_add_distrib,
    sum_sub_distrib,Bool.false_eq_true,if_true,if_false,mul_zero,sum_const_zero,le_refl]

theorem collect (s : Bool → Bool) {m : Bool → Bool → ℤ}
    (h : ∀ u v, Fixed.real (m u v) ≤ P.minorant s u v) :
    (∑ u, ∑ v, volume T g E u v * Fixed.real (m u v)) ≤ P.revenue T g E := by
  have a : (∑ u, ∑ v, volume T g E u v * P.minorant s u v) ≤ P.revenue T g E := by
    rw [← volume_eq]
    exact integral_mono (value_int T g _).integrableOn (P.price_int T g).integrableOn
      (P.minorant_le T g s)
  exact le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h u v) (volume_range T g E u v).1) a

end Plane

def Settles {n : ℕ} (T : Tile) (g : Box.Pair) (P : Plane) (B C : Book n) :=
  ∀ E, Step B C (P.moments T g E) (P.revenue T g E)

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

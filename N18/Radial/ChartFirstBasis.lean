import N18.Radial.ChartFirstPayment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Real Mesh Finset Bank Pay Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


abbrev Corners := Bool → Bool → ℝ

variable (T : Tile) (g : Box.Pair) (E : Set Table)

def basis (u v : Bool) : Table → ℝ := columnValue g.1 g.2 (T.node u v).coeff

def volume (u v : Bool) : ℝ := ∫ x in E, basis T g u v x ∂tableLaw

def value (f : Corners) (x : Table) := ∑ u, ∑ v, basis T g u v x * f u v

def onTile (x : Table) := (x.1.2,x.2) = g ∧ T.owns x.1.1

theorem basis_nonnegative (u v : Bool) (x : Table) : 0 ≤ basis T g u v x := by
  unfold basis columnValue
  split
  · exact ((T.node u v).coeff_range _).1
  · exact le_rfl

theorem basis_int (u v : Bool) : Integrable (basis T g u v) tableLaw :=
  column_integrable _ _ (T.node u v).coeff_int

theorem volume_range (u v : Bool) : volume T g E u v ∈ Icc 0 (T.node u v).limit :=
  ⟨integral_nonneg (basis_nonnegative T g u v),
    (setIntegral_le_integral (basis_int T g u v) (ae_of_all _ (basis_nonnegative T g u v))).trans
      ((T.node u v).column_mean _ _)⟩

theorem value_at (f : Corners) {x : Table} (h : onTile T g x) :
    value T g f x = T.value f x.1.1 := by
  simp only [value,basis,columnValue,Prod.mk.eta,if_pos h.1]
  exact T.local_sum h.2 f

theorem value_off (f : Corners) {x : Table} (h : ¬onTile T g x) : value T g f x = 0 := by
  have e (u v : Bool) : basis T g u v x = 0 := by
    simp only [basis,columnValue,Prod.mk.eta]
    split
    · exact T.outside (fun ht => h ⟨by assumption,ht⟩) _ _
    · rfl
  simp [value,e]

theorem value_int (f : Corners) : Integrable (value T g f) tableLaw :=
  integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
    (basis_int T g u v).mul_const _

theorem volume_eq (f : Corners) :
    (∫ x in E, value T g f x ∂tableLaw) = ∑ u, ∑ v, volume T g E u v * f u v := by
  unfold value
  have hi (u v : Bool) : Integrable (fun x => basis T g u v x * f u v) (tableLaw.restrict E) :=
    ((basis_int T g u v).mul_const _).integrableOn
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hi u v))]
  exact sum_congr rfl fun u _ => by
    rw [integral_finsetSum _ (fun v _ => hi u v)]
    exact sum_congr rfl fun v _ => integral_mul_const _ _

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

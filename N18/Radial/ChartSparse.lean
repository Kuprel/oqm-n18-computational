import N18.Radial.ChartCostPanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


def slots (f : Slot → ℤ) : ℤ :=
  (f (true,0) + (f (true,1) + f (true,2))) +
  (f (false,0) + (f (false,1) + f (false,2)))

theorem slots_eq (f : Slot → ℤ) : slots f = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp [slots,Fin.sum_univ_succ]

variable (L : Layout) (p : L.Sites)

theorem at_two (a : Axis) : L.featureWord p a =
    (if a.1 = L.first p then L.lowerWord p a.2 else 0) +
    (if a.1 = L.second p then L.upperWord p a.2 else 0) := by
  rw [Layout.featureWord]
  by_cases e : a.1 = L.first p
  · simp only [e,if_true,L.separate p,if_false,add_zero]
  · simp only [e,if_false,zero_add]

def sparse (l r : Fin 22) (u v : Slot → ℤ) (w : Axis → ℤ) :=
  up (slots (fun i => u i*w (l,i)) + slots (fun i => v i*w (r,i))) Fixed.unit

theorem sparse_ok (w : Axis → ℤ) :
    sparse (L.first p) (L.second p) (L.lowerWord p) (L.upperWord p) w = dotWord L p w := by
  rw [sparse,slots_eq,slots_eq,dotWord]
  conv_rhs =>
    arg 1
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [at_two,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',Finset.mem_univ,if_true]

end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball

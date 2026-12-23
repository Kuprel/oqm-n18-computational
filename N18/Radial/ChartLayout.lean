import N18.Radial.ChartParallels

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Real Mesh Fixed Fixed.Circle

structure Layout where
  rows : Fin 13 → ℕ
  cols : ℕ
  rp : ∀ i, 0 < rows i
  cp : 0 < cols

namespace Layout
variable (L : Layout)

def row (i : Fin 13) := atPart (angle i.val) (angle (i.val+1)) (L.rows i)

def col := atPart 0 π L.cols

def dy (i : Fin 13) := (angle (i.val+1)-angle i.val)/L.rows i

def dx := π/L.cols

theorem yGap (i : Fin 13) (j : ℕ) : L.row i (j+1) - L.row i j = L.dy i :=
  increment _ _ _ _

theorem xGap (j : ℕ) : L.col (j+1) - L.col j = L.dx := by
  simp only [col,increment,sub_zero,dx]

theorem row_range (i : Fin 13) {j : ℕ} (hj : j ≤ L.rows i) :
    L.row i j ∈ Icc (angle i.val) (angle (i.val+1)) := within (incline i) (L.rp i) hj

theorem col_range {j : ℕ} (hj : j ≤ L.cols) :
    L.col j ∈ Icc (0:ℝ) π := within pi_pos L.cp hj

theorem row_low (i : Fin 13) {j : ℕ} (hj : j ≤ L.rows i) :
    0 ≤ L.row i j := (latitude i).lo.trans (L.row_range i hj).1

theorem row_high (i : Fin 13) {j : ℕ} (hj : j ≤ L.rows i) :
    L.row i j ≤ π/2 := (L.row_range i hj).2.trans (latitude i).hi

theorem row_step (i : Fin 13) (j : ℕ) : L.row i j < L.row i (j+1) :=
  increasing (incline i) (L.rp i) j

theorem col_step (j : ℕ) : L.col j < L.col (j+1) :=
  increasing pi_pos L.cp j

theorem between (i : Fin 13) (j : Fin (L.rows i)) :
    Latitude (L.row i j.val) (L.row i (j.val+1)) :=
  ⟨L.row_low i j.isLt.le,(L.row_step i _).le,L.row_high i j.isLt⟩

theorem row_chain (i : Fin 13) {r : ℝ} (h : r ∈ Ioc (sin (angle i.val)) (sin (angle (i.val+1)))) :
    ∃! j : Fin (L.rows i), r ∈ Ioc (sin (L.row i j.val)) (sin (L.row i (j.val+1))) := by
  apply unique_chain (f := fun j => sin (L.row i j)) (fun j => (L.between i j).mono)
  change r ∈ Ioc (sin (atPart (angle i.val) (angle (i.val+1)) (L.rows i) 0))
    (sin (atPart (angle i.val) (angle (i.val+1)) (L.rows i) (L.rows i)))
  rwa [Fixed.Circle.start _ _ _,Fixed.Circle.stop _ _ (L.rp i)]

theorem larger (i : Fin 13) (j : Fin (L.rows i)) {r : ℝ}
    (h : r ∈ Ioc (sin (L.row i j.val)) (sin (L.row i (j.val+1)))) :
    r ∈ Ioc (sin (angle i.val)) (sin (angle (i.val+1))) := by
  have a : Latitude (angle i.val) (L.row i j.val) :=
    ⟨(latitude i).lo,(L.row_range i j.isLt.le).1,L.row_high i j.isLt.le⟩
  have b : Latitude (L.row i (j.val+1)) (angle (i.val+1)) :=
    ⟨L.row_low i j.isLt,(L.row_range i j.isLt).2,(latitude i).hi⟩
  exact ⟨a.mono.trans_lt h.1,h.2.trans b.mono⟩

end Layout
end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball

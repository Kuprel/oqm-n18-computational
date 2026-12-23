import N18.Radial.ChartVicinity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

variable (L : Layout)

def core (i : Fin 13) (j : ℕ) :=
  L.dy i * cos (L.row i j) / 2

def offset (i : Fin 13) (j : ℕ) :=
  sin (L.row i j) * L.dy i * L.dy i / 6

def side (i : Fin 13) (j : ℕ) (b : Bool) :=
  if b then L.core i j + L.offset i j else L.core i j - L.offset i j

theorem dy_pos (i : Fin 13) : 0 < L.dy i :=
  div_pos (sub_pos.mpr (incline i)) (Nat.cast_pos.mpr (L.rp i))

theorem rise (i : Fin 13) (j : Fin (L.rows i)) (b : Bool) :
    cap (chooseSide (L.row i j.val) (L.row i (j.val+1)) b)
        (chooseSide (L.row i j.val) (L.row i (j.val+1)) (!b)) =
      L.side i (place j b).val b := by
  cases b
  · simp only [cap,chooseSide,Bool.false_eq_true,if_false,Bool.not_false,if_true,place,
      Fin.val_castSucc,side,core,offset,yGap,abs_of_pos (L.dy_pos i)]
    ring
  · have h : L.row i j.val - L.row i (j.val+1) = -L.dy i := by
      rw [← L.yGap i j.val,neg_sub]
    simp only [cap,chooseSide,Bool.false_eq_true,if_false,Bool.not_true,if_true,place,
      Fin.val_succ,side,core,offset,h,abs_neg,abs_of_pos (L.dy_pos i)]
    ring

theorem across (j : ℕ) :
    (L.col (j+1)-L.col j)/2/π = 1/(2*(L.cols:ℝ)) := by
  rw [L.xGap,dx]
  have p : (0:ℝ) < L.cols := Nat.cast_pos.mpr L.cp
  field_simp

theorem vertex_value (v : L.Cells) (b d : Bool) :
    ((L.grid.tile v).node b d).limit =
      L.side (L.location v b d).2.1.1 (L.location v b d).2.1.2.val b *
        (1/(2*(L.cols:ℝ))) := by
  rcases v with ⟨ab,⟨i,j⟩,k⟩
  simp only [Corner.limit,Tile.node,grid,panel,location,L.rise,L.across]

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball

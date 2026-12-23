import N18.Radial.ChartLayout

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

variable (L : Layout)

abbrev Cells := (Bool × Bool) × (Σ i, Fin (L.rows i)) × Fin L.cols
abbrev Sites := (Bool × Bool) × (Σ i, Fin (L.rows i + 1)) × Fin (L.cols + 1)

def place {n : ℕ} (j : Fin n) (b : Bool) := if b then j.succ else j.castSucc

def location (v : L.Cells) (b d : Bool) : L.Sites :=
  (v.1,⟨v.2.1.1,place v.2.1.2 b⟩,place v.2.2 d)

def panel (i : Fin 13) (j : Fin (L.rows i)) (k : Fin L.cols) : Tile where
  a := L.row i j.val
  b := L.row i (j.val+1)
  d := L.col k.val
  e := L.col (k.val+1)
  lat := L.between i j
  lon₀ := (L.col_range k.isLt.le).1
  lon₁ := (L.col_range k.isLt).2
  vert := L.row_step i _
  horiz := L.col_step _

def grid : Grid L.Cells L.Sites where
  tile v := L.panel v.2.1.1 v.2.1.2 v.2.2
  kind v := v.1
  address := L.location

theorem partition : L.grid.partition := by
  intro z φ hz hφ ab
  obtain ⟨i,hi,iu⟩ := parallels.meridian hz
  obtain ⟨j,hj,ju⟩ := L.row_chain i hi
  obtain ⟨k,hk,ku⟩ := (meridians _ L.cp).side hφ
  refine ⟨(ab,⟨i,j⟩,k),⟨rfl,hj,hk⟩,?_⟩
  rintro ⟨cd,⟨p,q⟩,s⟩ ⟨ha,hb,hc⟩
  have ep := iu p (L.larger p q hb)
  subst p
  exact Prod.ext ha.symm (Prod.ext (congrArg (Sigma.mk i) (ju q hb)) (ku s hc))

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartMidPine
import N18.Radial.ChartFirstFixedRowsProof

namespace N18.Radial.Fast.PriceRows.Pine

open Direct (roundedUp_eq)
open N18.Interpolation.LabelLaw.Ball.Chart

theorem plain_eq (z : ℤ) (q : Six) :
    (plain z q).get = fun i => PackedCost.times z (from6 q i) := by
  funext i
  rcases i with ⟨b,i⟩
  cases b <;> fin_cases i <;> rfl

theorem scale_eq (z : ℤ) (q : Six) :
    scale z q (row (from6 q)) = plain z q := by
  rw [scale]
  split
  · next h =>
    simp only [row,pack,allowed,Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨a,b,c⟩,d,e,f⟩,u⟩
    simp only [row,pack,roundedUp_eq u a,roundedUp_eq u b,roundedUp_eq u c,
      roundedUp_eq u d,roundedUp_eq u e,roundedUp_eq u f]
    rfl
  · rfl

theorem sum_eq (a b x y : ℤ) : sum a b x y = up (a*x+b*y) Word.unit := by
  unfold sum
  dsimp only
  split
  · exact PackedCost.finish_ok
      (PackedCost.merge_ok (PackedCost.term_ok _ _) (PackedCost.term_ok _ _) (by decide))
      (by assumption) (by decide)
  · rfl

theorem point_eq (d : Guide) (z : Strip) (m : ℤ) (q : Six) :
    point d z m q (row (from6 q)) =
      Layout.point d ⟨z.first,z.second,(fun i => PackedCost.times z.left (from6 q i)),
        (fun i => PackedCost.times z.right (from6 q i)),m,z.nominal⟩ := by
  simp only [point,scale_eq,plain_eq,sum_eq]
  rfl

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem slice_eq (d : Guide) (z : Latitude) (y : Cache c Direction) :
    slice d z y (cache fun j => row (from6 (y.get j).az)) = Layout.slice d z y := by
  simp only [slice,cache_ok,point_eq,Layout.slice,Layout.weights,keep6_ok]
  rfl

theorem setup_eq (d : Guide) (z : (i : Fin 13) → Fin (r i) → Latitude) (y : Fin c → Direction) :
    setup d z y = Layout.setup d z y := by
  simp only [setup,slice_eq,Layout.setup]

def board (L : Lattice.Layout) :=
  let h := FixedRows.data L
  setup (r:=numRows L) guide (fun i j => FixedRows.latitude (h.get i) j.val)
    (FixedAngle.direction L)

theorem board_eq (L : Lattice.Layout) :
    board L = FixedRows.board L := by
  rw [board,setup_eq]
  rfl

end N18.Radial.Fast.PriceRows.Pine

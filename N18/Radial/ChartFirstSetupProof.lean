import N18.Radial.ChartFirstSetup
import N18.Radial.ChartFirstPricedRun

namespace N18.Radial.Fast.PriceRows.Layout

open N18.Interpolation.LabelLaw.Ball.Chart

theorem sum_eq (D : Cache 22 ℤ) (w : Weights) :
    sum (fold6 w.low) (fold6 w.high) D w = w.dot (fun a => D.get a.1) := by
  simp only [sum,Weights.dot,fold6,add_mul]

theorem point_eq (d : Guide) (w : Weights) :
    point d w = makeSite w (fun a => d.price.get a.1) (fun a => d.corner.get a.1) := by
  simp only [point,makeSite,sum_eq,PackedCost.times_eq]

theorem weights_eq (z : Latitude) (y : Direction) (g : Pair) :
    weights z y g = makeWeights z y g := by
  simp only [weights,makeWeights,PackedCost.times_eq]

theorem slice_eq {c : ℕ} (d : Guide) (z : Latitude) (y : Cache c Direction) :
    slice d z y = assemble d z y := by
  simp only [slice,assemble,weights_eq,point_eq]
  rfl

theorem setup_eq {r : Fin 13 → ℕ} {c : ℕ} (d : Guide)
    (z : (i : Fin 13) → Fin (r i) → Latitude) (y : Fin c → Direction) :
    setup d z y = prepare d z y := by
  simp only [setup,prepare,slice_eq]

def board (L : Lattice.Layout) :=
  let v := latitudes L
  setup (r:=numRows L) guide (fun i j => v.get i j.val) (direction L)

theorem board_eq (L : Lattice.Layout) : board L = fresh L := by
  rw [board,setup_eq]
  rfl

end N18.Radial.Fast.PriceRows.Layout

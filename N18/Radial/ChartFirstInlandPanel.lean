import N18.Radial.ChartLatitudeFastInput

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Chart.First.Anisotropic Mesh Chart.Lattice Fast.Refine Chart.North

variable (L : Layout) (B : Chart.Series.Block)

def input :=
  let S := Fixed.Series.stride B
  Fast.Input.mk (Fast.Branch.sweeps Batch.innerEngine B) (Fast.cache fun i => Fast.encodeSizes (S.sizes L i))

theorem input_eq : input L B =
    Fast.data L (Batch.innerEngine.formula B) (Fixed.Series.stride B) := by
  simp only [input,Fast.Branch.sweeps_eq,Fast.quick_ok,Fast.gathered_ok,Fast.data]

def cached (b : Chart.Series.Side) (t : ℕ) :=
  let D := Fast.PriceRows.Layout.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  corner L D I J b t

def sheet (u : Chart.Series.Cell) : Base.Data L :=
  Panel.merge (cached L B u.bias u.tilt.1) (cached L B u.bias u.tilt.2)

theorem sheet_eq (u : Chart.Series.Cell) :
    sheet L B u = North.compute L (Batch.innerEngine.formula B) (Fixed.Series.stride B) u := by
  simp only [sheet,cached,corner,Panel.merge_eq,Fast.PriceRows.Layout.board_eq,Fast.fresh_ok,
    input_eq,North.compute]
  unfold edge code Fixed.Series.endpoint
  apply congrArg (Fast.Refine.Rectangle.lower _ _ _ _)
  funext i
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true]

open Chart.Lattice Chart.Series Fast.Refine

variable {P : Type}
    (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ) (prepare : Side → P)
    (check : P → Side → Side → Base.Data L → Bool)

def batch :=
  let D := Fast.PriceRows.Layout.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  Panel.batch D I J code c cs t ts prepare check

theorem batch_eq :
    batch L B c cs t ts prepare check =
      (edges t ts).all (fun h => (edges c cs).all fun b =>
        check (prepare b) b h (sheet L B ⟨B.polar,b,h⟩)) := by
  unfold batch
  rw [Panel.batch_eq]
  rfl

theorem batch_ok {b h : Side} (hb : b ∈ edges c cs) (ht : h ∈ edges t ts)
    (v : batch L B c cs t ts prepare check = true) :
    check (prepare b) b h (sheet L B ⟨B.polar,b,h⟩) = true := by
  rw [batch_eq] at v
  exact List.all_eq_true.mp (List.all_eq_true.mp v h ht) b hb

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball

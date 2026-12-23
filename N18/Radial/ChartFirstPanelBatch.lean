import N18.Radial.ChartFirstPanelRowsProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial
noncomputable section

namespace Chart.First.Anisotropic
open Chart.Lattice Chart.Series Fast.Refine

variable {P : Type} (L : Layout) (B : Block)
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

end Chart.First.Anisotropic
end
end N18.Interpolation.LabelLaw.Ball

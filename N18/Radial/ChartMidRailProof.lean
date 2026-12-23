import N18.Radial.ChartMidRail
import N18.Radial.ChartMidPorchProof

namespace N18.Radial.Fast.Refine.Latitude.Porch

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem square_eq (Z : Test r c) (i : Fin 13) (j : Fin (r i)) (k : Fin c) (g : Pair) :
    square i (row Z i) j k g = panel (Basal.quad Z (g,⟨i,j⟩,k)) := by
  simp only [square,Basal.quad]
  split
  · simp only [row,Basal.correct,panel,Test.quad,Fast.save4_ok,Fast.cache_ok]
    apply congrArg save4
    funext a
    split <;> rfl
  · simp only [row,panel,Test.quad,Fast.save4_ok,Fast.cache_ok]

theorem collect_eq : collect (r:=r) (c:=c) = Terrace.collect := by
  funext Z H
  simp only [collect,Terrace.collect,square_eq,cover_eq]

theorem run_eq : run (r:=r) (c:=c) = Joint.run := by
  rw [← Terrace.run_eq]
  funext D dy X H depth fuel R M
  unfold run Terrace.run
  rw [collect_eq]

end N18.Radial.Fast.Refine.Latitude.Porch

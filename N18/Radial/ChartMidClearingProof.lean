import N18.Radial.ChartMidClearing
import N18.Radial.ChartMidTenderProof
import N18.Radial.ChartMidRailProof

namespace N18.Radial.Fast.Refine.Latitude.Tender

theorem propose_eq : propose = Chunks.propose := by
  funext M z D A xs depth last B
  induction depth generalizing last B with
  | zero => rfl
  | succ d ih =>
    rw [propose,Chunks.propose]
    simp only [release_eq,ih]

theorem next_eq : next = Chunks.next := by
  funext M z D xs
  simp only [next,Chunks.next,propose_eq,release_eq]

theorem rounds_eq : rounds = Chunks.rounds := by
  funext M z fuel D xs vs
  induction fuel generalizing D xs vs with
  | zero => rfl
  | succ n ih =>
    rw [rounds,Chunks.rounds]
    simp only [next_eq,ih]

theorem guides_eq : guides = Chunks.guides := by
  funext xs R M fuel
  simp only [guides,Chunks.guides,rounds_eq]

theorem settle_eq {n : ℕ} : settle (n:=n) = Chunks.settle := by
  funext xs v R M
  simp only [settle,Chunks.settle,check_eq,credit_eq]

theorem run_eq {r : Fin 13 → ℕ} {c : ℕ} : run (r:=r) (c:=c) = Joint.run := by
  rw [← Porch.run_eq]
  funext D dy X H depth fuel R M
  unfold run Porch.run
  rw [guides_eq]
  simp only [settle_eq]

end N18.Radial.Fast.Refine.Latitude.Tender

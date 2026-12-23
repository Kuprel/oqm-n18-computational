import N18.Radial.ChartMidFunds
import N18.Radial.ChartMidTallyProof

namespace N18.Radial.Fast.Refine.Latitude.Chunks

theorem propose_eq : propose = Joint.propose := by
  funext M z D A xs depth last B
  induction depth generalizing last B with
  | zero => rfl
  | succ d ih =>
    rw [propose,Joint.propose]
    simp only [release_eq,ih]

theorem next_eq : next = Joint.next := by
  funext M z D xs
  simp only [next,Joint.next,propose_eq,release_eq]

theorem rounds_eq : rounds = Joint.rounds := by
  funext M z fuel D xs vs
  induction fuel generalizing D xs vs with
  | zero => rfl
  | succ n ih =>
    rw [rounds,Joint.rounds]
    simp only [next_eq,ih]

theorem guides_eq : guides = Joint.guides := by
  funext xs R M fuel
  simp only [guides,Joint.guides,rounds_eq,debit_eq,Roll.start]

theorem settle_eq {n : ℕ} : settle (n:=n) = Express.settle := by
  funext xs v R M
  simp only [settle,Express.settle,credit_eq]

theorem run_eq {r : Fin 13 → ℕ} {c : ℕ} : run (r:=r) (c:=c) = Joint.run := by
  funext D dy X H depth fuel R M
  unfold run Joint.run
  rw [guides_eq]
  simp only [settle_eq]

end N18.Radial.Fast.Refine.Latitude.Chunks

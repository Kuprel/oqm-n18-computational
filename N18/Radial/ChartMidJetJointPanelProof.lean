import N18.Radial.ChartMidJetJointPanel
import N18.Radial.ChartMidJetJointProof
import N18.Radial.ChartFirstBranchCatalog

namespace N18.Radial.Fast.Refine.Panel

open N18.Interpolation.LabelLaw.Ball.Chart

variable {r : Fin 13 → ℕ} {k : ℕ} {P : Type}

theorem joint_eq (D : Board r k) (I : Input)
    (h : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source) :
    joint (P:=P) D I = quick D I := by
  funext J code c cs t ts prepare check
  simp only [joint,quick,ShortProduct.Joint.field_eq _ _ _ _ _ h]

theorem joint_branch (D : Board r k) (G : Batch.Engine) (B : Series.Block)
    (w : Cache 13 Sizes) : joint (P:=P) D ⟨Branch.sweeps G B,w⟩ = quick D ⟨Branch.sweeps G B,w⟩ := by
  apply joint_eq
  intro i
  simp only [Branch.sweeps,cache_ok]

end N18.Radial.Fast.Refine.Panel

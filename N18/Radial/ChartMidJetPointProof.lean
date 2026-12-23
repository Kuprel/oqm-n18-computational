import N18.Radial.ChartMidJetPoint
import N18.Radial.ChartMidJetSignsProof

namespace N18.Radial.Fast.ShortProduct.Lanes

theorem exactRoot_eq (n : ℕ) : exactRoot n = Nat.sqrt n := by
  dsimp only [exactRoot]
  split
  · rename_i h
    apply le_antisymm
    · exact le_of_not_gt fun z => (Nat.lt_succ_sqrt n).not_ge
        ((Nat.mul_le_mul z z).trans h.1)
    · exact le_of_not_gt fun z => h.2.not_ge
        ((Nat.mul_le_mul z z).trans (Nat.sqrt_le n))
  · rfl

theorem root_eq (x : ℤ) : root x = Word.root x := by
  simp only [root,exactRoot_eq,Word.root]

theorem descend_eq {x : Word} (hx : Bolt.nearby x = true) (p : List Word) :
    descend x p = Fused.descend x p := by
  have a := (near_bounds ((Bolt.nearby_eq x).symm.trans hx)).2
  induction p with
  | nil => rfl
  | cons a₀ p ih =>
    rw [descend,Fused.descend,ih]
    split
    · rename_i h
      have b := (near_bounds ((Bolt.nearby_eq _).symm.trans h)).2
      have lo : Small (if (0:UInt64).toInt64 ≤ (Fused.descend x p).lo then x.lo else x.hi) := by
        split
        · exact a.1
        · exact a.2.1
      have hi : Small (if (Fused.descend x p).hi ≤ (0:UInt64).toInt64 then -x.lo else -x.hi) := by
        split
        · exact small_neg a.1
        · exact small_neg a.2.1
      rw [floor_eq lo b.1,floor_eq hi b.2.1]
    · rfl

theorem eval_eq (x : Word) (p : List Word) : eval x p = Fused.eval x p := by
  rw [eval,Fused.eval]
  split
  · rename_i h
    exact descend_eq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1).1 _
  · rfl

theorem run_eq (t : Tree) (d : Route) : run t d = Fused.run t d := by
  induction t generalizing d with
  | leaf => simp only [run,Fused.run,eval_eq]
  | node _ _ _ il ir => cases d <;> simp only [run,Fused.run,il,ir]

theorem query_eq (t : Table) (d : Scan) : query t d = Fused.query t d := by
  cases d <;> simp only [query,Fused.query,negative,Fused.negative,run_eq]

theorem value_eq : value = Fused.value := by
  funext t l z u
  simp only [value,Fused.value,pair,Fused.pair,query_eq,acc_eq,interpolate_eq]

theorem sample_eq : sample = Fused.sample := by
  funext t i l q
  simp only [sample,Fused.sample,read,Fused.read,measure,Fused.measure,acc_eq,interpolate_eq]

theorem bounds_eq : bounds = Fused.bounds := by
  funext B z u
  simp only [bounds,hull,acc_eq,Fused.bounds,Fused.hull]

theorem normal_eq : normal = Fused.normal := by
  funext x
  simp only [normal,Fused.normal,ShortProduct.root_eq,root_eq,mul_eq]

theorem project_eq : project = Fused.project := by
  funext A d
  simp only [project,Fused.project,mul_eq,acc_eq]

theorem nearbyX_eq : nearbyX = Fused.nearbyX := by
  funext x r
  simp only [nearbyX,Fused.nearbyX,normal_eq,mul_eq]

theorem motion_eq : motion = Fused.motion := by
  funext F y p x
  simp only [motion,Fused.motion,mul_eq,acc_eq,normal_eq]

theorem tensor_eq : tensor = Fused.tensor := by
  funext d B P
  simp only [tensor,Fused.tensor,bend2,Fused.bend2,bend,Fused.bend,acc_eq,mul_eq]

end N18.Radial.Fast.ShortProduct.Lanes

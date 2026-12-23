import N18.Radial.MeshBudget

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

theorem cover_chain {n : ℕ} {f : ℕ → ℝ} {t : ℝ} (ht : t ∈ Ioc (f 0) (f n)) :
    ∃ i : Fin n, t ∈ Ioc (f i.val) (f (i.val+1)) := by
  induction n with
  | zero => exact (ht.1.not_ge ht.2).elim
  | succ n ih =>
    rcases le_or_gt t (f n) with h|h
    · obtain ⟨i,hi⟩ := ih ⟨ht.1,h⟩
      exact ⟨i.castSucc,hi⟩
    exact ⟨Fin.last n,h,ht.2⟩

theorem chain_le {n : ℕ} {f : ℕ → ℝ} (hm : ∀ i : Fin n, f i.val ≤ f (i.val+1))
    {i j : ℕ} (h : i ≤ j) (he : j ≤ n) : f i ≤ f j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ j ih =>
    rcases h.eq_or_lt with e|e
    · exact e ▸ le_rfl
    exact (ih (by omega) (by omega)).trans (hm ⟨j,by omega⟩)

theorem unique_chain {n : ℕ} {f : ℕ → ℝ}
    (hm : ∀ i : Fin n, f i.val ≤ f (i.val+1)) {t : ℝ} (ht : t ∈ Ioc (f 0) (f n)) :
    ∃! i : Fin n, t ∈ Ioc (f i.val) (f (i.val+1)) := by
  obtain ⟨i,hi⟩ := cover_chain ht
  refine ⟨i,hi,fun j hj => le_antisymm ?_ ?_⟩
  · by_contra! h
    exact hj.1.not_ge (hi.2.trans (chain_le hm (Nat.succ_le_of_lt h) j.isLt.le))
  · by_contra! h
    exact hi.1.not_ge (hj.2.trans (chain_le hm (Nat.succ_le_of_lt h) i.isLt.le))

/-- Each axis may use unequal spacings. -/
structure Axis (n : ℕ) (endpt : ℝ) where
  x : ℕ → ℝ
  start : x 0 = 0
  last : x n = endpt
  step : ∀ i : Fin n, x i.val < x (i.val+1)

namespace Axis
variable {n : ℕ} {s : ℝ} (A : Axis n s)

theorem mono {i j : ℕ} (h : i ≤ j) (he : j ≤ n) : A.x i ≤ A.x j :=
  chain_le (fun k => (A.step k).le) h he

theorem low (i : Fin n) : 0 ≤ A.x i.val :=
  A.start.ge.trans (A.mono (Nat.zero_le _) i.isLt.le)

theorem high (i : Fin n) : A.x (i.val+1) ≤ s :=
  (A.mono (show i.val+1 ≤ n from i.isLt) le_rfl).trans A.last.le

theorem side {t : ℝ} (ht : t ∈ Ioc (0:ℝ) s) :
    ∃! i : Fin n, t ∈ Ioc (A.x i.val) (A.x (i.val+1)) := by
  apply unique_chain (fun i => (A.step i).le)
  rwa [A.start,A.last]

theorem band (B : Axis n span) (i : Fin n) : Latitude (B.x i.val) (B.x (i.val+1)) :=
  ⟨B.low i,(B.step i).le,B.high i⟩

theorem meridian (B : Axis n span) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    ∃! i : Fin n, z ∈ Ioc (sin (B.x i.val)) (sin (B.x (i.val+1))) := by
  apply unique_chain (f := fun i => sin (B.x i)) (fun i => (B.band i).mono)
  rw [B.start,B.last,span,sin_zero,sin_pi_div_two]
  exact ⟨hz.1,hz.2.le⟩
end Axis
end Mesh
end
end N18.Interpolation.LabelLaw.Ball

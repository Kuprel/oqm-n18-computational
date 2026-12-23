import N18.Radial.ChartMidTerrace
import N18.Radial.ChartMidFundsProof

namespace N18.Radial.Fast.Refine.Latitude.Terrace

open Express

theorem floor_eq (use a b : Bool) (d : Floor) :
    baseLine use (d.branch a b) = (baseLine use d).branch a b := by
  cases use <;> cases a <;> cases b <;> rfl

theorem pick_eq (w : Two ℤ) (d : Floor) (q : Quad) (B : Book 1) :
    pick w d q (Roll.capture B).rev = (Roll.capture (Posting.pick gather w d q B)).rev := by
  rw [← Roll.pick_eq]
  rfl

theorem cover_eq (n : ℕ) (W : Spacing) (d : Floor) (use : Bool) (q : Quad) (B : Book 1) :
    cover n (prepare n W d) use q (Roll.capture B).rev =
      (Roll.capture (Posting.cover gather n W (save2 (Posting.weight W))
        (baseLine use d) q B)).rev := by
  induction n generalizing W d q B with
  | zero => exact pick_eq _ _ _ _
  | succ n ih =>
    rw [prepare,cover,Posting.cover]
    cases q.cut false with
    | none => exact pick_eq _ _ _ _
    | some a =>
      cases a
      · simp only [Bool.false_eq_true,if_false,Thunk.get,ih]
        rfl
      · simp only [if_true,Bool.false_eq_true,if_false,Thunk.get,ih,floor_eq]

theorem sync {n : ℕ} {f : List Asset → Fin n → List Asset}
    {g : Book 1 → Fin n → Book 1} {B : Book 1}
    (step : ∀ C i, f (Roll.capture C).rev i = (Roll.capture (g C i)).rev) :
    Fin.foldl n f (Roll.capture B).rev = (Roll.capture (Fin.foldl n g B)).rev := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ,Fin.foldl_succ,step]
    exact ih (fun C i => step C i.succ)

theorem collect_eq {r : Fin 13 → ℕ} {c : ℕ} (Z : Test r c) (H : Cache 13 Word) :
    collect Z H = (Roll.capture (Posting.collect Z H gather)).rev := by
  have e : [] = (Roll.capture (Book.empty 1)).rev := rfl
  simp only [collect,e,Posting.collect]
  apply sync
  intro B i
  apply sync
  intro C j
  apply sync
  intro D k
  simp only [allFour,cover_eq]
  rfl

theorem run_eq {r : Fin 13 → ℕ} {c : ℕ} : run (r:=r) (c:=c) = Joint.run := by
  rw [← Chunks.run_eq]
  funext D dy X H depth fuel R M
  dsimp only [run,Chunks.run]
  rw [collect_eq]
  simp only [Roll.capture,List.reverse_reverse]
  rw [List.reverse_reverse]

end N18.Radial.Fast.Refine.Latitude.Terrace

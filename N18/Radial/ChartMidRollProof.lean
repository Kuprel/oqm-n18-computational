import N18.Radial.ChartMidRoll
import N18.Radial.ChartMidDeskProof

namespace N18.Radial.Fast.Refine.Latitude.Roll

open Express

def capture (B : Book 1) : Buffer :=
  ⟨(inventory B).reverse,(inventory B).foldl Express.enter start⟩

theorem append (xs : List (Charge 1)) (u v : List Asset) :
    xs.foldl (fun ys e => pack e :: ys) (u++v) =
      xs.foldl (fun ys e => pack e :: ys) u ++ v := by
  induction xs generalizing u with
  | nil => rfl
  | cons e xs ih => exact ih (pack e::u)

theorem gather_eq (B : Book 1) (w : Weights) (m : ℤ) :
    inventory (gather B w m) = inventory B ++ [pack ⟨w,⟨0,0,0⟩,m⟩] :=
  append B.entries [] _

theorem push_eq (B : Book 1) (w : Weights) (m : ℤ) :
    push (capture B) w m = capture (gather B w m) := by
  simp only [capture,gather_eq,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.foldl_append,List.foldl_cons,List.foldl_nil,push,Desk.enter_eq]
  rfl

theorem pick_eq (w : Two ℤ) (d : Floor) (q : Quad) (B : Book 1) :
    pick w d q (capture B) = capture (Posting.pick gather w d q B) := by
  simp only [pick,Posting.pick,send,push_eq]

theorem cover_eq (depth : ℕ) (W : Spacing) (w : Two ℤ) (d : Floor) (q : Quad) (B : Book 1) :
    cover depth W w d q (capture B) = capture (Posting.cover gather depth W w d q B) := by
  induction depth generalizing W w d q B with
  | zero => exact pick_eq _ _ _ _
  | succ n ih =>
    rw [cover,Posting.cover]
    cases q.cut false with
    | none => exact pick_eq _ _ _ _
    | some a => simp only [ih]

theorem sync {n : ℕ} {f : Buffer → Fin n → Buffer} {g : Book 1 → Fin n → Book 1} {B : Book 1}
    (step : ∀ C i, f (capture C) i = capture (g C i)) :
    Fin.foldl n f (capture B) = capture (Fin.foldl n g B) := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ,Fin.foldl_succ,step]
    exact ih (fun C i => step C i.succ)

theorem collect_eq {r : Fin 13 → ℕ} {c : ℕ} (Z : Test r c) (H : Cache 13 Word) :
    collect Z H = capture (Posting.collect Z H gather) := by
  have e : empty = capture (Book.empty 1) := rfl
  simp only [collect,e,Posting.collect]
  apply sync
  intro B i
  apply sync
  intro C j
  apply sync
  intro D k
  simp only [allFour,cover_eq]

theorem settle_eq {n : ℕ} : settle (n:=n) = Express.settle := by
  funext xs v R M
  simp only [settle,Express.settle,Desk.issue_eq]

theorem run_eq {r : Fin 13 → ℕ} {c : ℕ} : run (r:=r) (c:=c) = Joint.run := by
  funext D dy X H depth fuel R M
  simp only [run,Joint.run,collect_eq,capture,List.reverse_reverse,settle_eq,guides,
    Joint.guides,start]
  rw [collect_eq]
  rfl

end N18.Radial.Fast.Refine.Latitude.Roll

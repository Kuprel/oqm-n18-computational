import N18.Radial.ChartMidForest
import N18.Radial.ChartMidVaultProof

namespace N18.Radial.Fast.Refine.Latitude.Forest

open Till (Note Panel)
open Terrace (baseLine)

theorem shift_eq (d : Floor) (a b : Bool) : shift d a b = d.branch a b := by
  cases a with
  | false => rfl
  | true =>
    rw [shift,if_pos rfl]
    split
    · next h =>
      rcases d with ⟨t,f⟩
      change f = 0 ∧ t = 0 at h
      obtain ⟨rfl,rfl⟩ := h
      cases b <;> rfl
    · rfl

theorem cover_eq (n m : ℕ) (h : n ≤ m) (W : Spacing) (d f : Floor) (use : Bool)
    (q : Panel) (xs : Array Note) :
    cover n (Terrace.prepare m W f) (baseLine use d) q xs =
      Vault.cover n (Terrace.prepare n W d) use q xs := by
  induction n generalizing m W d f q xs with
  | zero => cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Terrace.prepare,Terrace.prepare,cover,Vault.cover]
      dsimp only
      cases Signal.axis q (Signal.neg q false) (Signal.neg q true) with
      | none => rfl
      | some a =>
        cases a
        · simp only [Bool.false_eq_true,↓reduceIte,Thunk.get,shift_eq,← Terrace.floor_eq,
            ih m (by omega)]
          rfl
        · simp only [Bool.false_eq_true,↓reduceIte,Thunk.get,shift_eq,← Terrace.floor_eq,
            ih m (by omega)]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem spacing_eq (Z : Test r c) (i : Fin 13) (j : Fin (r i)) :
    spacing (r:=r) (c:=c) Z.board Z.dy i j = Posting.spacing Z i j := rfl

theorem collect_eq (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word)
    (m : ℕ) (h : Z.depth ≤ m) :
    collect T (prepare (r:=r) (c:=c) Z.board Z.dy m) Z H = Vault.collect T Z H := by
  simp only [collect,Vault.collect,prepare,keep_ok,cache_ok,spacing_eq Z,cover_eq _ _ h]

theorem run_eq (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (n m : ℕ) (h : n ≤ m) :
    run (Depot.board (r:=r) (c:=c) D) (prepare (r:=r) (c:=c) D dy m) D dy X H n =
      Joint.run (r:=r) (c:=c) D dy X H n := by
  rw [← Vault.run_eq]
  funext fuel R M
  unfold run Vault.run
  dsimp only
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,n⟩
  have e := collect_eq (Depot.board (r:=r) (c:=c) D) Z H m h
  dsimp only [Z] at e
  rw [e]

end N18.Radial.Fast.Refine.Latitude.Forest

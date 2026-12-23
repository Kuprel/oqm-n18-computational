import N18.Radial.ChartMidJetIndex
import N18.Radial.ChartMidJetBorrowProof

namespace N18.Radial.Fast.ShortProduct.DirectPath

theorem atom_ok (n : ℕ) (r : Route) (e : Leaf) (t : Tree) (p : List Word)
    (h : locate n r = some e) (h' : leaf n e.key t = some p) :
    Borrow.eval e.point p = Borrow.run t r := by
  induction n generalizing r e t with
  | zero =>
    cases r <;> simp [locate] at h
    subst e
    cases t <;> simp [leaf] at h'
    subst p
    rfl
  | succ n ih =>
    cases r with
    | left _ r =>
      cases e₀ : locate n r with
      | none => simp [locate,e₀] at h
      | some u =>
        simp [locate,e₀] at h
        subst e
        cases t with
        | leaf => simp [leaf] at h'
        | node _ l t =>
          change leaf (n+1) (2*u.key) _ = _ at h'
          have zm : (2*u.key) % 2 = 0 := by omega
          have zd : (2*u.key) / 2 = u.key := by omega
          rw [leaf,if_pos zm,zd] at h'
          exact ih r u l e₀ h'
    | right _ r =>
      cases e₀ : locate n r with
      | none => simp [locate,e₀] at h
      | some u =>
        simp [locate,e₀] at h
        subst e
        cases t with
        | leaf => simp [leaf] at h'
        | node _ l t =>
          change leaf (n+1) (2*u.key+1) _ = _ at h'
          have zm : (2*u.key+1) % 2 ≠ 0 := by omega
          have zd : (2*u.key+1) / 2 = u.key := by omega
          rw [leaf,if_neg zm,zd] at h'
          exact ih r u t e₀ h'
    | _ => simp [locate] at h

open Edges

theorem select_pos (n : ℕ) (m : Mark) (e : Junction) (h : select n m = some e) :
    0 < e.key := by
  induction n generalizing m e with
  | zero => cases m <;> simp [select] at h
  | succ n ih =>
    cases m with
    | left r | right r =>
      cases e₀ : select n r with
      | none => simp [select,e₀] at h
      | some u =>
        simp [select,e₀] at h
        subst e
        have h₁ := ih _ _ e₀
        dsimp only
        omega
    | both =>
      simp [select] at h
      subst e
      exact Nat.zero_lt_one
    | _ => simp [select] at h

theorem cross_ok (n : ℕ) (m : Mark) (e : Junction) (t : Tree) (k : Index)
    (ls rs : Array Word) (c d : Index)
    (h : select n m = some e) (h' : junction n e.key t k = some (.node ls rs c d)) :
    (ls[e.l]?.getD Word.zero).hull (rs[e.r]?.getD Word.zero) = Borrow.visit t k m := by
  induction n generalizing m e t k with
  | zero => cases m <;> simp [select] at h
  | succ n ih =>
    cases m with
    | left r =>
      cases e₀ : select n r with
      | none => simp [select,e₀] at h
      | some u =>
        simp [select,e₀] at h
        subst e
        have h₁ := select_pos n r u e₀
        cases t with
        | leaf => simp [junction] at h'
        | node _ l t =>
          cases k with
          | tip => simp [junction] at h'
          | node _ _ a b =>
            change junction (n+1) (2*u.key) _ _ = _ at h'
            have zi : 2*u.key ≠ 1 := by omega
            have zm : (2*u.key) % 2 = 0 := by omega
            have zd : (2*u.key) / 2 = u.key := by omega
            rw [junction,if_neg zi,if_pos zm,zd] at h'
            exact ih r u l a e₀ h'
    | right r =>
      cases e₀ : select n r with
      | none => simp [select,e₀] at h
      | some u =>
        simp [select,e₀] at h
        subst e
        have h₁ := select_pos n r u e₀
        cases t with
        | leaf => simp [junction] at h'
        | node _ l t =>
          cases k with
          | tip => simp [junction] at h'
          | node _ _ a b =>
            change junction (n+1) (2*u.key+1) _ _ = _ at h'
            have zi : 2*u.key+1 ≠ 1 := by omega
            have zm : (2*u.key+1) % 2 ≠ 0 := by omega
            have zd : (2*u.key+1) / 2 = u.key := by omega
            rw [junction,if_neg zi,if_neg zm,zd] at h'
            exact ih r u t b e₀ h'
    | both =>
      simp [select] at h
      subst e
      cases t <;> cases k <;> simp [junction] at h'
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h'
      rfl
    | _ => simp [select] at h

end N18.Radial.Fast.ShortProduct.DirectPath

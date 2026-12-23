import N18.Radial.ChartMidShortcut
import N18.Radial.ChartMidJetJointProof

namespace N18.Radial.Fast.ShortProduct.Shortcuts

open Fused (full twice left right shift)
open DirectPath (locate)

theorem lk (i d k : ℕ) : i+d*(2*k) = i+(d+d)*k := by ring
theorem rk (i d k : ℕ) : i+d*(2*k+1) = i+d+(d+d)*k := by ring

theorem point_acc (n : ℕ) (x : Word) (i d : ℕ) :
    point n x i d = (locate n (Fused.path n x)).map (fun t => ⟨i+d*t.key,t.point⟩) := by
  induction n generalizing x i d with
  | zero => simp [point,locate,Fused.path]
  | succ n ih =>
    rw [point,Fused.path]
    split
    · rfl
    · dsimp only
      split
      · simp only [locate,ih,Option.map_map,Function.comp_def,lk]
      · split
        · simp only [locate,ih,Option.map_map,Function.comp_def,rk]
        · rfl

theorem point_eq (n : ℕ) (x : Word) : point n x 0 1 = locate n (Fused.path n x) := by
  rw [point_acc]
  cases locate n (Fused.path n x) <;> simp

theorem whole_eq (n : ℕ) (x : Word) : whole n x = Edges.whole n (Fused.path n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [whole,Fused.path]
    split
    · assumption
    · dsimp only
      rename_i h
      simp only [Bool.not_eq_true] at h
      rw [h]
      split
      · rfl
      · split <;> rfl

theorem border_acc (s : Bool) (n : ℕ) (x : Word) (i : ℕ) :
    border s n x i = (Edges.border s n (Fused.path n x)).map (i+·) := by
  induction n generalizing x i with
  | zero => simp [border,Fused.path,Edges.border]
  | succ n ih =>
    rw [border,Fused.path]
    split
    · simp [Edges.border]
    · dsimp only
      split
      · cases s <;> simp [Edges.border,ih,Function.comp_def,Nat.add_assoc]
      · split
        · cases s <;> simp [Edges.border,ih,Function.comp_def,Nat.add_assoc]
        · cases s
          · simp only [Bool.false_eq_true,if_false,whole_eq,Edges.border]
            split <;> simp [ih,Function.comp_def,Nat.add_assoc]
          · simp only [if_true,whole_eq,Edges.border]
            split <;> simp [ih,Function.comp_def,Nat.add_assoc]

theorem border_eq (s : Bool) (n : ℕ) (x : Word) :
    border s n x 0 = Edges.border s n (Fused.path n x) := by
  rw [border_acc]
  cases Edges.border s n (Fused.path n x) <;> simp

theorem edge_acc (n : ℕ) (x : Word) (i d : ℕ) :
    edge n x i d =
      (DirectPath.select n (Edges.mark n (Fused.path n x))).map (fun t => ⟨i+d*t.key,t.l,t.r⟩) := by
  induction n generalizing x i d with
  | zero => rfl
  | succ n ih =>
    rw [edge,Fused.path]
    split
    · rfl
    · dsimp only
      split
      · simp only [Edges.mark,DirectPath.select,ih,Option.map_map,Function.comp_def,lk]
      · split
        · simp only [Edges.mark,DirectPath.select,ih,Option.map_map,Function.comp_def,rk]
        · simp only [Edges.mark,border_eq]
          cases Edges.border true n (Fused.path n (twice x)) <;>
            cases Edges.border false n (Fused.path n (shift (twice x))) <;>
              simp [DirectPath.select]

theorem edge_eq (n : ℕ) (x : Word) :
    edge n x 0 1 = DirectPath.select n (Edges.mark n (Fused.path n x)) := by
  rw [edge_acc]
  cases DirectPath.select n (Edges.mark n (Fused.path n x)) <;> simp

end N18.Radial.Fast.ShortProduct.Shortcuts

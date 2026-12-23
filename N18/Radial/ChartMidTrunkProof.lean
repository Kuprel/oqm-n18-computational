import N18.Radial.ChartMidTrunk
import N18.Radial.ChartMidPitchProof

namespace N18.Radial.Fast.ShortProduct.Trunk

theorem use (l h : Int64) : Bolt.usable (word l h) = light l h := by
  simp only [Bolt.usable,word,Option.isNone_none,Bool.true_and,light]

theorem twice {l h : Int64} (w : safe l h = true) :
    Fused.twice (word l h) = word (low l h) (high l h) := by
  rw [Fused.twice,if_pos (by rw [use]; exact ((Bool.and_eq_true ..).mp w).1)]
  rfl

theorem shift {l h : Int64} (w : safe l h = true) :
    Fused.shift (word (low l h) (high l h)) = word (tail (low l h)) (tail (high l h)) := by
  simp only [Fused.shift,use,((Bool.and_eq_true ..).mp w).2,↓reduceIte]
  rfl

theorem point_eq (n : ℕ) (l h : Int64) (i d : ℕ) :
    point n l h i d = Shortcuts.point n (word l h) i d := by
  induction n generalizing l h i d with
  | zero => rfl
  | succ n ih =>
    rw [point]
    split
    · next w =>
      rw [Shortcuts.point]
      simp only [twice w,shift w,ih]
    · rfl

theorem border_eq (s : Bool) (n : ℕ) (l h : Int64) (i : ℕ) :
    border s n l h i = Shortcuts.border s n (word l h) i := by
  induction n generalizing l h i with
  | zero => rfl
  | succ n ih =>
    rw [border]
    split
    · next w =>
      rw [Shortcuts.border]
      simp only [twice w,shift w,ih]
    · rfl

theorem edge_eq (n : ℕ) (l h : Int64) (i d : ℕ) :
    edge n l h i d = Shortcuts.edge n (word l h) i d := by
  induction n generalizing l h i d with
  | zero => rfl
  | succ n ih =>
    rw [edge]
    split
    · next w =>
      rw [Shortcuts.edge]
      simp only [twice w,shift w,border_eq,ih]
      cases Shortcuts.border true n (word (low l h) (high l h)) 0 <;>
        cases Shortcuts.border false n (word (tail (low l h)) (tail (high l h))) 0 <;> rfl
    · rfl

theorem locate_eq (x : Word) : locate x = Shortcuts.point 11 x 0 1 := by
  rcases x with ⟨l,h,_|w⟩
  · exact point_eq ..
  · rfl

theorem fork_eq (x : Word) : fork x = Shortcuts.edge 11 x 0 1 := by
  rcases x with ⟨l,h,_|w⟩
  · exact edge_eq ..
  · rfl

end N18.Radial.Fast.ShortProduct.Trunk

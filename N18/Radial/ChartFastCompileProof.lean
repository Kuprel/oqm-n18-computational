import N18.Radial.ChartFastCompile
import N18.Radial.ChartFastCheck

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


namespace Raw

def encode (v : Interval) : Raw := ⟨v.a,v.b⟩

variable (a b : Interval) (p : List Interval) (s : Bool)

theorem plus_eq : (encode a).plus (encode b) = encode (a.add b) := rfl
theorem merge_eq : (encode a).merge (encode b) = encode (a.hull b) := rfl
theorem whole_eq : (encode a).whole = encode (Series.full.mul a) := rfl
theorem div_eq (d : ℤ) : (encode a).divBy d = encode (a.quo d) := rfl

theorem bound_eq : bound (p.map encode) = encode (Series.evaluate Series.full p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.map_cons,bound,ih,whole_eq,plus_eq,Series.evaluate]

theorem trim_eq (n : ℕ) : trim n (p.map encode) = (Series.truncate n p).map encode := by
  induction n generalizing p with
  | zero => simp only [trim,Series.truncate,bound_eq,List.map_cons,List.map_nil]
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p => simp only [trim,List.map_cons,ih,Series.truncate]

theorem carry_eq :
    carry s (encode a) (p.map encode) = (Series.push s a p).map encode := by
  induction p generalizing a with
  | nil => rfl
  | cons c p ih =>
    cases s <;> simp only [List.map_cons,carry,div_eq,ih,Series.push,
      Bool.false_eq_true,if_false,if_true,plus_eq]

theorem shift_eq : shift s (p.map encode) = (Series.rebase s p).map encode := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.map_cons,shift,ih,carry_eq,Series.rebase]

def encodePair (u : Series.Tree) := (encode u.whole,encodeTree u)

theorem build_eq (ns : List ℕ) : build ns (p.map encode) = encodePair (Series.compile ns p) := by
  induction ns generalizing p with
  | nil =>
    have h : (p.map encode).map (fun a => a.divBy 1048576) =
        (p.map (fun c => c.quo Series.guardBits)).map encode := by
      simp only [List.map_map]
      rfl
    rw [build,h,bound_eq,Series.compile,encodePair,Series.Tree.terminal,
      Series.Tree.whole,encodeTree,List.map_map]
    rfl
  | cons n ns ih =>
    simp only [build,shift_eq,trim_eq,ih,encodePair,merge_eq,Series.compile,
      Series.Tree.merge,Series.Tree.whole,encodeTree]
    rfl

end Raw
end N18.Radial.Fast

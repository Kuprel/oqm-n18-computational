import N18.Radial.ChartFastTree
import N18.Radial.ChartFastBounds

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


theorem evaluate_ok (x : Word) (p : List Interval) :
    (evaluate x (p.map Word.encode)).interval = Series.evaluate x.interval p := by
  induction p with
  | nil => exact Word.zero_ok
  | cons a p ih => simp only [List.map_cons,evaluate,Series.evaluate,Word.add_ok,Word.encode_ok,
      Word.prod_ok, ih]

def encodeTree : Series.Tree → Tree
  | .leaf v p => .leaf (Word.encode v) (p.map Word.encode)
  | .node v l r => .node (Word.encode v) (encodeTree l) (encodeTree r)

theorem direct_ok (t : Series.Tree) (fine : Bool) (b : Word) :
    ((encodeTree t).direct fine b).interval = t.query fine b.interval := by
  induction t generalizing b with
  | leaf v p => cases fine <;> simp [encodeTree,Tree.direct,Series.Tree.query,evaluate_ok]
  | node v l r ih jh =>
    rw [encodeTree,Tree.direct,Series.Tree.query]
    simp only [Word.spans_ok,Word.left_ok,Word.right_ok,Word.two_ok]
    split
    · exact Word.encode_ok _
    · split
      · rw [ih,Word.two_ok]
      · split
        · rw [jh,Word.sub_ok,Word.one_ok,Word.two_ok]
        · rw [Word.hull_ok,ih,jh,Word.two_ok,Word.sub_ok,Word.one_ok,Word.two_ok]

theorem path_here (n : ℕ) (x : Word) : (path n x).here = x := by
  cases n with
  | zero => rfl
  | succ n => rw [path]; simp only; split_ifs <;> rfl

theorem run_eq (t : Tree) (n : ℕ) (b : Word) (fine : Bool) :
    t.run fine (path n b) = t.direct fine b := by
  induction n generalizing b t with
  | zero =>
    cases t with
    | leaf v p => rw [Tree.run,Tree.direct,path_here]
    | node v l r => rw [path,Tree.run]
  | succ n ih =>
    cases t with
    | leaf v p => rw [Tree.run,Tree.direct,path_here]
    | node v l r =>
      rw [path,Tree.direct]
      simp only
      split_ifs <;> simp only [Tree.run,ih]

theorem run_ok (t : Series.Tree) (n : ℕ) (x : Word) (fine : Bool) :
    ((encodeTree t).run fine (path n x)).interval = t.query fine x.interval := by
  rw [run_eq,direct_ok]

def encodeTable (t : Series.Table) : Table :=
  ⟨encodeTree t.pos,encodeTree t.neg,t.odd⟩

theorem negative_ok (t : Series.Table) (x : Word) (fine : Bool) :
    ((encodeTable t).negative fine (path 11 x.opp)).interval = t.negative fine x.interval := by
  obtain ⟨p,n,odd⟩ := t
  cases odd <;> simp [Table.negative,encodeTable,Series.Table.negative,run_ok]

@[simp] theorem query_ok (t : Series.Table) (x : Word) (fine : Bool) :
    ((encodeTable t).query fine (scan x)).interval = t.query fine x.interval := by
  rw [scan,Series.Table.query]
  change ((encodeTable t).query fine (if 0 ≤ x.interval.a then Scan.right (path 11 x)
    else if x.interval.b ≤ 0 then Scan.left (path 11 x.opp)
    else Scan.both (path 11 x) (path 11 x.opp))).interval = _
  split
  · exact run_ok t.pos _ x fine
  · split
    · exact negative_ok t x fine
    · rw [Table.query,Word.hull_ok,negative_ok]
      exact congrArg (fun z => Interval.hull z _) (run_ok t.pos _ x fine)

end N18.Radial.Fast

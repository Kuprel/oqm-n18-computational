import N18.Radial.ChartFirstBranch
import N18.Radial.ChartFirstBandsRun

namespace N18.Radial.Fast.Branch

theorem clip_eq (a : Raw) : clip a = a.whole := by
  simp only [clip,Raw.whole,up,Word.unit,Raw.mk.injEq]
  constructor <;> omega

theorem bound_eq (p : List Raw) : bound p = Raw.bound p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [bound,Raw.bound,clip_eq,ih]

theorem trim_eq (n : ℕ) (p : List Raw) : trim n p = Raw.trim n p := by
  induction n generalizing p with
  | zero => rw [trim,Raw.trim,bound_eq]
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p => rw [trim,Raw.trim,ih]

theorem half_eq (a : Raw) (d : ℤ) : (a.divBy 2).divBy d = a.divBy (2*d) := by
  simp only [Raw.divBy,up,neg_neg,Int.ediv_ediv_of_nonneg (show (0:ℤ) ≤ 2 by decide)]

theorem carry_eq (a : Raw) (p : List Raw) :
    Raw.carry false a p = a :: p.map (fun z => z.divBy 2) := by
  induction p generalizing a with
  | nil => rfl
  | cons z p ih => rw [Raw.carry,ih]; rfl

theorem shrink_eq (p : List Raw) (d : ℤ) :
    shrink p d = (Raw.shift false p).map (fun z => z.divBy d) := by
  induction p generalizing d with
  | nil => rfl
  | cons z p ih =>
    simp only [shrink,Raw.shift,carry_eq,List.map_cons,List.map_map,Function.comp_def,half_eq,ih]

theorem left_eq (p : List Raw) : left p = Raw.shift false p := by
  cases p with
  | nil => rfl
  | cons a p => rw [left,Raw.shift,carry_eq,shrink_eq]

theorem build_eq (ns : List ℕ) (p : List Raw) : build ns p = Raw.build ns p := by
  induction ns generalizing p with
  | nil => simp only [build,Raw.build,bound_eq]
  | cons a ns ih => simp only [build,Raw.build,trim_eq,left_eq,ih]

end N18.Radial.Fast.Branch

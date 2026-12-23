import N18.Radial.ChartFirstInlandThin
import N18.Radial.ChartTinyNativeRead
import N18.Radial.ChartTinyDeltaSpin

namespace N18.Radial.TinyNative.Thin

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_eq)

theorem scan_eq (i j : Key) (ps : List Patch) : scan i j ps = Coeff.lookup i j ps := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : i = q.left ∧ j = q.right
    · rw [scan,Coeff.lookup,if_pos h,if_pos h,ih]
    · simp only [scan,Coeff.lookup,h,if_false,ih]
      simp [Coeff.zero,Coeff.plus]

theorem rows_eq (ps : List Patch) : rows ps = pack ps := by
  simp only [rows,pack,scan_eq]

theorem matrixCache_eq (ps : List Patch) : matrixCache ps = TinyNative.matrixCache ps := by
  rw [matrixCache,rows_eq]
  rfl

def keep (i : Axis) : Axis := (i.1,true,i.2.2)

theorem half_eq {α : Type} (f : Axis → α) :
    half f = tabulate (fun i => f (keep i)) := rfl

private def same (U V : Cells) : Prop :=
  ∀ r : ℚ, ∀ i j : Axis,
    max (Cap.chord r (U (keep i) (keep j)) (V (keep i) (keep j)))
      (Cap.chord r (U (keep i) (Cap.swap (keep j))) (V (keep i) (Cap.swap (keep j)))) =
    max (Cap.chord r (U i j) (V i j))
      (Cap.chord r (U i (Cap.swap j)) (V i (Cap.swap j)))

private theorem signs (a b : List Patch) :
    same (TinyNative.matrixCache a).read (TinyNative.matrixCache b).read := by
  rintro r ⟨x,p,y⟩ ⟨u,q,v⟩
  simp only [keep,Cap.swap,Index.read,TinyNative.matrixCache,get_eq]
  cases p <;> cases q
  · rfl
  · exact max_comm _ _
  · exact max_comm _ _
  · rfl

private theorem single (U V : Cells) (h : same U V) (r : ℚ) :
    point U V r = Cap.clip U V r r := by
  simp only [point,half_eq,Cap.clip,Cap.peak,max_self]
  apply congrArg tabulate
  funext i
  apply congrArg tabulate
  funext j
  exact h r i j

private theorem shuffle (a b c d : ℚ) :
    max (max a b) (max c d) = max (max a c) (max b d) := by
  rw [max_assoc,max_left_comm b c,max_assoc]

private theorem double (U V : Cells) (h : same U V) (l u : ℚ) :
    hull (Cap.clip U V l l) (Cap.clip U V u u) = Cap.clip U V l u := by
  simp only [hull,half_eq,Cap.clip]
  apply congrArg tabulate
  funext i
  apply congrArg tabulate
  funext j
  simp only [Index.read,get_eq,Cap.peak,max_self]
  rw [h l i j,h u i j]
  exact shuffle _ _ _ _

theorem point_eq (a b : List Patch) (r : ℚ) :
    point (TinyNative.matrixCache a).read (TinyNative.matrixCache b).read r =
      Cap.clip (TinyNative.matrixCache a).read (TinyNative.matrixCache b).read r r :=
  single _ _ (signs a b) r

theorem hull_eq (a b : List Patch) (l u : ℚ) :
    hull (Cap.clip (TinyNative.matrixCache a).read (TinyNative.matrixCache b).read l l)
         (Cap.clip (TinyNative.matrixCache a).read (TinyNative.matrixCache b).read u u) =
      Cap.clip (TinyNative.matrixCache a).read (TinyNative.matrixCache b).read l u :=
  double _ _ (signs a b) l u

theorem trio_eq (D : Key → Node) (base top : List Entry) (l u : ℚ) :
    trio D base top l u = Delta.Paired.trio D base top l u := by
  simp only [trio,matrixCache_eq,point_eq,hull_eq,Delta.Paired.trio]

theorem board_eq (D : Key → Node) (base top : List Entry) (l u : ℚ) :
    board D base top l u = Cap.board D base top l u := by
  rw [board,trio_eq]
  rfl

theorem arc_eq (U V : Cells) (l u : ℚ) : arc U V l u = Delta.Orbit.clip U V l u := by
  simp only [arc,half_eq,Delta.Orbit.clip]
  rfl

theorem orbit_eq (D : Key → Node) (base top : List Entry) (l u : ℚ) :
    orbit D base top l u = Delta.Orbit.board D base top l u := by
  simp only [orbit,matrixCache_eq,arc_eq,Delta.Orbit.board]

open Delta

theorem assemble_eq (D : Key → Node) (bot top : List Entry)
    (l u : ℚ) (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) :
    assemble D bot top l u t c g r gs = Delta.assemble D bot top l u t c g r gs := by
  simp only [assemble,board_eq,Delta.assemble]

theorem spin_eq (D : Key → Node) (bot top : List Entry)
    (l u : ℚ) (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) :
    spin D bot top l u t c g r gs = Delta.Orbit.assemble D bot top l u t c g r gs := by
  simp only [spin,orbit_eq,Delta.Orbit.assemble]

end N18.Radial.TinyNative.Thin

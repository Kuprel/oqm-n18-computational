import N18.Radial.ChartMidTape

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)

namespace Tape

/-- A site may have different ranks in different mass intervals. -/
structure Stage (G : Layout) where
  positive : ℕ
  negative : ℕ
  plan : Whole.Plan G positive negative

variable {G : Layout}

def Stage.ofPlan {k m : ℕ} (P : Whole.Plan G k m) : Stage G := ⟨k,m,P⟩

def path (V : Shelf.Fences G) (g : Geometry) (X : Quilt.Boxes G) (η : ℚ)
    (b : ℕ) : ℕ → List (Stage G) → Bool
  | _,[] => false
  | a,h::t =>
    decide (h.plan.a = a) && accept V g X η h.plan &&
      (if t.isEmpty then decide (h.plan.b = b) else path V g X η b h.plan.b t)

theorem path_ok {w : Site} (hw : w.Valid) (ht : w.Tables)
    {n : ℕ} (hn : n ≤ 5) (r : Quilt.ready (Quilt.sheet G w n))
    {L : List (Stage G)} {a b : ℕ} {η : ℚ}
    (h : path (Shelf.fences G) (Whole.data w) (Quilt.sheet G w n) η b a L) :
    w.Check a b η := by
  induction L generalizing a with
  | nil => simp [path] at h
  | cons p ps ih =>
    rw [path,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,accept_eq,Shelf.accept_eq] at h
    have c := Whole.accept_ok hw ht hn r h.1.2
    rw [← h.1.1]
    by_cases e : ps.isEmpty
    · rw [if_pos e,decide_eq_true_eq] at h
      rw [← h.2]
      exact c
    · rw [if_neg e] at h
      exact c.merge (ih h.2)

structure Request (G : Layout) where
  low : ℕ
  high : ℕ
  margin : ℚ
  stages : List (Stage G)

def complete (w : Site) : List (Request G) → Prop
  | [] => True
  | r::t => w.Check r.low r.high r.margin ∧ complete w t

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Request G)) :=
  let X := Shelf.board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  Quilt.ready X && L.all fun r => path V g X r.margin r.high r.low r.stages

theorem batch_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    {L : List (Request G)} (h : batch w n G L) : complete w L := by
  simp only [batch,Shelf.board_eq,Shelf.sheet_eq,Shelf.geometry_eq,Bool.and_eq_true] at h
  obtain ⟨r,h⟩ := h
  induction L with
  | nil => trivial
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact ⟨path_ok hw ht hn r h.1,ih h.2⟩

end Tape

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

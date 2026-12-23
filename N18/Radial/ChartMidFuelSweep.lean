import N18.Radial.ChartMidShift

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open Shelf (Fences)
namespace Turbo
open Whole Tape
variable {k m : ℕ} {G : Layout}

def candidate (b : Fuel.Basis) (V : Fences G) (g : Geometry) (X : Page G) (η : ℚ)
    (P : Whole.Plan G k m) :=
  let F := P.model
  decide (0 < F.bound) && F.okay g && F.radius g &&
    chain b V g.z F X P.dual (Whole.start g F P.dual (lower P.dual P.a P.b)) η 0 P.left &&
    chain b V g.z F X P.dual (Whole.start g F P.dual (upper P.dual P.a P.b)) η 0 P.right

theorem candidate_ok (V : Fences G) (g : Geometry) (X : Page G) (η : ℚ)
    (P : Whole.Plan G k m) (h : candidate basis V g X η P) :
    ∃ left right, Sweep.candidate V g X η {P with left, right} := by
  simp only [candidate,Bool.and_eq_true] at h
  obtain ⟨l,hl⟩ := chain_ok _ _ _ _ _ _ _ _ _ h.1.2
  obtain ⟨r,hr⟩ := chain_ok _ _ _ _ _ _ _ _ _ h.2
  refine ⟨l,r,?_⟩
  simp only [Sweep.candidate,Bool.and_eq_true]
  exact ⟨⟨h.1.1,hl⟩,hr⟩

def travel (p : Fuel.Basis) (V : Fences G) (g : Geometry) (X : Page G) (η : ℚ)
    (b : ℕ) : ℕ → List (Stage G) → Bool
  | _,[] => false
  | a,h::t =>
    decide (h.plan.a = a) && candidate p V g X η h.plan &&
      (if t.isEmpty then decide (h.plan.b = b) else travel p V g X η b h.plan.b t)

theorem travel_ok (V : Fences G) (g : Geometry) (X : Page G) (η : ℚ)
    (b a : ℕ) (L : List (Stage G)) (h : travel basis V g X η b a L) :
    ∃ M, M.isEmpty = L.isEmpty ∧ Sweep.travel V g X η b a M := by
  induction L generalizing a with
  | nil => simp [travel] at h
  | cons s t ih =>
    rw [travel,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨left,right,hp⟩ := candidate_ok _ _ _ _ _ h.1.2
    let v := Stage.ofPlan {s.plan with left, right}
    by_cases e : t.isEmpty
    · rw [if_pos e] at h
      refine ⟨[v],rfl,?_⟩
      rw [Sweep.travel,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨h.1.1,hp⟩,h.2⟩
    · rw [if_neg e] at h
      obtain ⟨qs,eq,hq⟩ := ih _ h.2
      refine ⟨v::qs,rfl,?_⟩
      rw [Sweep.travel,Bool.and_eq_true,Bool.and_eq_true,eq,if_neg e]
      exact ⟨⟨h.1.1,hp⟩,hq⟩

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Request G)) :=
  let X := Docket.board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  let Y := rows X
  let b := basis
  Quilt.ready X && L.all fun r => travel b V g Y r.margin r.high r.low r.stages

theorem batch_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    {L : List (Request G)} (h : batch w n G L) : complete w L := by
  simp only [batch,Docket.board_eq,Shelf.board_eq,Shelf.sheet_eq,Shelf.geometry_eq,
    Bool.and_eq_true] at h
  obtain ⟨r,h⟩ := h
  induction L with
  | nil => trivial
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨qs,_,hq⟩ := travel_ok _ _ _ _ _ _ _ h.1
    rw [Sweep.travel_eq] at hq
    exact ⟨path_ok hw ht hn r hq,ih h.2⟩

end Turbo

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

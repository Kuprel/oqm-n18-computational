import N18.Radial.ChartFirstSparse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Pay Fixed Fast.Refine


variable {n : ℕ}

def values (V : Fast.Sheet n) (k : Fin n) (i : Axis) := real (V.atKey k i)

def ledger (B : Book n) (k : Fin n) (i : Axis) := mass (B.table.atKey k i)

/-- What an update of the accumulator certifies. It permits the final price
to be computed from the aggregate ledger after all updates. -/
def Step (B C : Book n) (H : Axis → ℝ) (d : ℝ) :=
  ∀ V : Fast.Sheet n, (∀ k i, 0 ≤ values V k i) →
    Receipted (values V) H d (ledger C - ledger B)
      (convertUnits (C.due V) - convertUnits (B.due V))

variable {B C D : Book n} {H J : Axis → ℝ} {d c : ℝ}

theorem Step.id (B : Book n) : Step B B 0 0 := by
  intro V _
  rw [sub_self,sub_self]
  exact Receipted.zero

theorem Step.add (h : Step B C H d) (g : Step C D J c) : Step B D (H+J) (d+c) := by
  intro V hv
  have t := (h V hv).add (g V hv)
  rw [add_comm (ledger C - ledger B),sub_add_sub_cancel,
      add_comm (convertUnits (C.due V) - _),sub_add_sub_cancel] at t
  exact t

theorem Step.mono (h : Step B C H d) (g : d ≤ c) : Step B C H c :=
  fun V hv => (h V hv).mono g

theorem Step.finish (h : Step (Book.empty n) B H d) (V : Fast.Sheet n)
    (hv : ∀ k i, 0 ≤ values V k i) :
    Receipted (values V) H d (ledger B) (convertUnits (B.due V)) := by
  have z : ledger (Book.empty n) = 0 := by
    funext k i
    change mass ((Batch.Ledger.empty n).atKey k i) = 0
    rw [Batch.Ledger.empty_get,mass_zero]
  have y : convertUnits ((Book.empty n).due V) = 0 := by
    change convertUnits 0 = 0
    simp [convertUnits]
  have a := h V hv
  rwa [z,y,sub_zero,sub_zero] at a

theorem cost_nonneg (V : Fast.Sheet n) (a : Charge n) : 0 ≤ convertUnits (Book.cost V a) :=
  le_trans (by simp [convertUnits] : 0 ≤ convertUnits 0) (convert_le (le_max_left _ _))

theorem due_push (B : Book n) (w : Fast.Weights) (s : Fast.Piece n) (m : ℤ)
    (V : Fast.Sheet n) :
    (B.push w s m).due V = B.due V + Book.cost V ⟨w,s,m*w.weight⟩ := by
  have shift (l : List (Charge n)) (a b : ℤ) :
      l.foldl (fun z u => z + Book.cost V u) (a+b) =
        l.foldl (fun z u => z + Book.cost V u) a + b := by
    induction l generalizing a with
    | nil => rfl
    | cons u l ih => rw [List.foldl_cons,List.foldl_cons,add_right_comm,ih]
  exact shift B.entries 0 _

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

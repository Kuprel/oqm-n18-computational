import N18.Radial.ChartBatchQuote

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


open Fixed.Series (Stride Formula endpoint stride limits stride_ok)
open Chart.Series (Block Cell Range edges Through)
open N18.Interpolation.LabelLaw.Ball.Offers (Patch highPairs outerPairs)
open Mesh (rad)


def point (c t : ℕ) : Cell := ⟨false,(c,c),(t,t)⟩

def under (F : Formula) (S : Stride) (s c t : ℕ) :=
  F.under S (design s) (point c t) Balance.floorWord (false,false)

def over (F : Formula) (S : Stride) (s c t : ℕ) :=
  F.over S (design s) (point c t) (false,false)

def Below (F : Formula) (S : Stride) (A : ℕ → ArrayK) (s r c t : ℕ) :=
  ∃ Q : Quote, Q.bottom (design s) (under F S s c t) (A c) r = true

def Above (F : Formula) (S : Stride) (A : ℕ → ArrayK) (s l r c t : ℕ) :=
  ∃ Q : Quote, Q.top (design s) (over F S s c t) (A c) r s l = true

def All (B : Block) (test : ℕ → ℕ → Prop) :=
  ∀ c ∈ B.c₀::B.cs, ∀ t ∈ B.t₀::B.ts, test c t

theorem end_mem {p : ℕ × ℕ} {a : ℕ} {l : List ℕ} (h : p ∈ edges a l) (b : Bool) :
    endpoint p b ∈ a::l := by
  induction l generalizing a with
  | nil => simp [edges] at h
  | cons u l ih =>
    rw [edges,List.mem_cons] at h
    rcases h with rfl|h
    · cases b <;> simp [endpoint]
    · exact List.mem_cons_of_mem _ (ih h)

theorem All.corners {B : Block} {test : ℕ → ℕ → Prop} {u : Cell}
    (h : All B test) (w : Range u B) (j : Box.Pair) :
    test (endpoint u.bias j.1) (endpoint u.tilt j.2) :=
  h _ (end_mem w.2.1 _) _ (end_mem w.2.2.1 _)

end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball

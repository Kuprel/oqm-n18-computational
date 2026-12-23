import N18.Radial.ChartModel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Series
open Mesh Real

def edges (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | b::xs => (a,b)::edges b xs

def tight (test : Test) (d b a : ℕ) : List ℕ → Bool
  | [] => a == b
  | x::xs => test a x d && tight test d b x xs

variable {test : Test} {f : ℕ → ℝ} {d a b : ℕ} {l : List ℕ}

theorem span (hs : Sound test f) (hc : tight test d b a l = true) :
    f a ≤ f b := by
  induction l generalizing a with
  | nil =>
    simp only [tight,beq_iff_eq] at hc
    exact le_of_eq (congrArg f hc)
  | cons x l ih =>
    rw [tight,Bool.and_eq_true] at hc
    exact (hs hc.1).1.trans (ih hc.2)

theorem cross (hs : Sound test f) (hc : tight test d b a l = true) (hab : f a < f b)
    {z : ℝ} (hz : z ∈ Icc (f a) (f b)) :
    ∃ v ∈ edges a l, z ∈ Icc (f v.1) (f v.2) ∧ f v.2 - f v.1 ≤ rad d := by
  induction l generalizing a with
  | nil =>
    simp only [tight,beq_iff_eq] at hc
    exact False.elim (hab.ne (congrArg f hc))
  | cons x l ih =>
    rw [tight,Bool.and_eq_true] at hc
    rw [edges]
    rcases le_or_gt z (f x) with h|h
    · exact ⟨(a,x),List.mem_cons_self,⟨hz.1,h⟩,(hs hc.1).2⟩
    obtain ⟨v,hv,g⟩ := ih hc.2 (h.trans_le hz.2) ⟨h.le,hz.2⟩
    exact ⟨v,List.mem_cons_of_mem _ hv,g⟩

def angle (t : ℕ) := arcsin (rad t)
def near : Test := fun x y d => close (x*1000000) (y*1000000) d

theorem near_spec : Sound near angle := by
  intro x y d h
  have e (a : ℕ) : arc (a*1000000) = angle a := by
    rw [arc,angle,rad,Nat.cast_mul]
    congr 1
    push_cast
    ring
  simpa only [e] using close_spec (show close (x*1000000) (y*1000000) d = true from h)

end Chart.Series
end
end N18.Interpolation.LabelLaw.Ball

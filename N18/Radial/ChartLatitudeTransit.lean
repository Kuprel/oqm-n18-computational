import N18.Radial.ChartLatitudeCrossing

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

open Arch.Directed

/-- Every crossing of an arc appears among the crossings of its subarcs. -/
def Transit (K : Bank.Rates) (D E : Rotation) (q : Axis → ℝ) : Prop :=
  ∀ i, Major (Arch.regular (crosses D E)) (billAt K i) (q i)

variable {K : Bank.Rates} {D M E : Rotation} {q r v : Axis → ℝ}

theorem Transit.widen (h : Transit K D E q) (hv : ∀ i, q i ≤ v i) : Transit K D E v :=
  fun i => (h i).widen (hv i)

theorem Transit.join (h : Transit K D M q) (g : Transit K M E r) :
    Transit K D E (fun i => q i + r i) := by
  intro i
  apply (h i).pair (g i)
  rintro x ⟨hx,hi⟩
  rcases crosses_split D M E hx with l|l
  · exact Or.inl ⟨l,hi⟩
  exact Or.inr ⟨l,hi⟩

theorem Transit.paid {T : Tilt}
    (h : Transit K (T.starRotation false) (T.starRotation true) q)
    (hv : ∀ i, q i ≤ T.c * v i) : FreeBound T K v := by
  intro i
  refine (h i).mono ?_ (fun _ _ => le_rfl) (hv i)
  exact fun _ hx => ⟨removed_cross T hx.1,hx.2⟩

theorem Transit.partition {n : ℕ} (D : ℕ → Rotation) (q : ℕ → Axis → ℝ)
    (h : ∀ j < n+1, Transit K (D j) (D (j+1)) (q j)) :
    Transit K (D 0) (D (n+1)) (fun i => ∑ j ∈ Finset.range (n+1), q j i) := by
  induction n with
  | zero => simpa only [Nat.zero_add,Finset.sum_range_one] using h 0 (by omega)
  | succ n ih =>
    simp only [Finset.sum_range_succ _ (n+1)]
    exact (ih (fun j hj => h j (by omega))).join (h (n+1) (by omega))

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

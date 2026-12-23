import N18.Radial.OfferColumn

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Offers

def total : List Patch → ℚ
  | [] => 0
  | p::ps => p.mass + total ps

def density (k : Bool) : List Patch → Pair → ℝ
  | [],_ => 0
  | p::ps,x => p.offer k x + density k ps x

def normalized (f : Pair → ℝ) :=
  Integrable f reference ∧ 0 ≤ᵐ[reference] f ∧ (∫ x, f x ∂reference) = 1

def check (ps : List Patch) := ps.all Patch.check && decide (total ps = 1)

theorem patch_law (k : Bool) {ps : List Patch} (h : ps.all Patch.check = true) :
    Integrable (density k ps) reference ∧ (∀ x, 0 ≤ density k ps x) ∧
      (∫ x, density k ps x ∂reference) = (total ps:ℝ) := by
  induction ps with
  | nil =>
    refine ⟨integrable_zero _ _ _,fun _ => le_rfl,?_⟩
    simp [total,density]
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hi,hn,he⟩ := ih h.2
    refine ⟨?_,fun x => ?_,?_⟩
    · exact (p.offer_int k h.1).add hi
    · exact add_nonneg (p.nonneg k h.1 x) (hn x)
    · simp only [density,total]
      rw [integral_add (p.offer_int k h.1) hi,p.offer_mass k h.1,he,Rat.cast_add]

theorem of_check (k : Bool) {ps : List Patch} (h : check ps = true) :
    normalized (density k ps) := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hi,hn,he⟩ := patch_law k h.1
  rw [h.2,Rat.cast_one] at he
  exact ⟨hi,ae_of_all _ hn,he⟩

def patch (d : ℕ) (u v : Node) (s b : Bool) (A B C : ℕ) : Patch :=
  ⟨u,v,s,b,(A:ℚ)/d,(B:ℚ)/d,(C:ℚ)/d⟩

end Offers

end
end N18.Interpolation.LabelLaw.Ball

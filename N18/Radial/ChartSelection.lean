import N18.Radial.ChartMixJet

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Jet

def Active (F G : Jet) :=
    (G = const 0 ∧ ∃ z ∈ cube Pair, F.val z < 0) ∨
    (G = F ∧ ∃ z ∈ cube Pair, 0 ≤ F.val z)

theorem active {F : Jet} (hf : F.Smooth) :
    Branch (fun z => max 0 (F.val z)) (Active F) := by
  intro x hx
  rcases lt_or_ge (F.val x) 0 with h|h
  · exact ⟨_,const_ok 0,max_eq_left h.le,fun _ _ => le_max_left _ _,.inl ⟨rfl,x,hx,h⟩⟩
  · exact ⟨_,hf,max_eq_right h,fun _ _ => le_max_right _ _,.inr ⟨rfl,x,hx,h⟩⟩

def selected (F : Bool → Jet) (G : Jet) :=
  ∃ A B, Active (F true) A ∧ Active (F false) B ∧ G = A.add B

def demand (F : Bool → Jet) (z : Point) :=
  max 0 ((F true).val z) + max 0 ((F false).val z)

theorem choose {F : Bool → Jet} (hf : ∀ a, (F a).Smooth) :
    Branch (demand F) (selected F) :=
  (active (hf true)).plus (active (hf false)) (fun A B a b => ⟨A,B,a,b,rfl⟩)

def residual (F : Bool → Jet) (I : Jet) (G : Jet) :=
  ∃ A, selected F A ∧ G = A.sub I

theorem complement {F : Bool → Jet} (hf : ∀ a, (F a).Smooth) {I : Jet} (hi : I.Smooth) :
    Branch (-(fun z => I.val z - demand F z)) (residual F I) := by
  intro x hx
  obtain ⟨A,hA,e,b,h⟩ := choose hf x hx
  refine ⟨A.sub I,hA.sub hi,?_,?_,A,h,rfl⟩
  · rw [Pi.neg_apply,neg_sub,sub_val,e]
  · intro y hy
    rw [Pi.neg_apply,neg_sub,sub_val]
    exact sub_le_sub (b _ hy) le_rfl

end Jet
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartJetFunctions

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


/-- At each point there is a smooth supporting function satisfying the specified tests. -/
def Branch (f : Point → ℝ) (P : Jet → Prop) :=
  ∀ x ∈ cube Pair, ∃ F : Jet, F.Smooth ∧ f x = F.val x ∧
    (∀ y ∈ cube Pair, F.val y ≤ f y) ∧ P F

namespace Branch

variable {f g : Point → ℝ} {P Q R : Jet → Prop}

theorem of_smooth {F : Jet} (hf : F.Smooth) (hp : P F) : Branch F.val P :=
  fun _ _ => ⟨F,hf,rfl,fun _ _ => le_rfl,hp⟩

theorem mono (hf : Branch f P) (h : ∀ F, P F → Q F) : Branch f Q := by
  intro x hx
  obtain ⟨F,a,b,c,d⟩ := hf x hx
  exact ⟨F,a,b,c,h F d⟩

theorem plus (hf : Branch f P) (hg : Branch g Q) (h : ∀ F G, P F → Q G → R (F.add G)) :
    Branch (fun x => f x+g x) R := by
  intro x hx
  obtain ⟨F,a,b,c,d⟩ := hf x hx
  obtain ⟨G,e,p,q,r⟩ := hg x hx
  exact ⟨F.add G,a.add e,congrArg₂ (· + ·) b p,
    fun y hy => add_le_add (c y hy) (q y hy),h _ _ d r⟩

theorem positive {F : Jet} (hf : F.Smooth) (h0 : P (Jet.const 0))
    (h1 : ∀ x ∈ cube Pair, 0 < F.val x → P F) : Branch (fun x => max 0 (F.val x)) P := by
  intro x hx
  rcases le_or_gt (F.val x) 0 with h|h
  · exact ⟨_,Jet.const_ok 0,max_eq_left h,fun _ _ => le_max_left _ _,h0⟩
  · exact ⟨_,hf,max_eq_right h.le,fun _ _ => le_max_right _ _,h1 x hx h⟩

theorem support (hf : Branch f P) {x y : Point} (hx : x ∈ cube Pair) (hy : y ∈ cube Pair)
    {r : ℝ} (h : ∀ F, P F → ∀ z ∈ cube Pair, -r ≤ quadratic (F.hess z) (y-x)) :
    Chord.Support (fun t => f (line x y t)) r 0 1 := by
  intro s hs
  obtain ⟨F,a,b,c,d⟩ := hf _ (in_cube hx hy hs)
  refine ⟨fun t => F.val (line x y t),fun t => linear (F.grad (line x y t)) (y-x),
    fun t => quadratic (F.hess (line x y t)) (y-x),b,?_,?_,?_,?_⟩
  · exact c _ (in_cube hx hy (left_mem_Icc.mpr zero_le_one))
  · exact c _ (in_cube hx hy (right_mem_Icc.mpr zero_le_one))
  · exact fun t ht => (a x hx y hy t ht).1.continuousAt.continuousWithinAt
  · intro t ht
    have hu := interior_subset ht
    exact ⟨(a x hx y hy t hu).1,(a x hx y hy t hu).2,h F d _ (in_cube hx hy hu)⟩

end Branch
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

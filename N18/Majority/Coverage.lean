import N18.Majority.Interpolation

/-!
# Coverage between neighboring values of the Schmidt bias

A band needs a single angular grid. Adjacent bands may have different grids,
prices and even different protocols at their common endpoint.
-/
noncomputable section
namespace N18.Majority
open Harmonic (prob between_laws)

def Sector (c s : ℝ) : Prop :=
  ∃ (m n : ℕ) (a : Design m n), Nonempty (Corridor a c s)

def Spans (l r : ℕ) : Prop :=
  ∀ (c s : ℝ), prob l ≤ c → c ≤ prob r → 0 ≤ s → c^2+s^2=1 → Sector c s

theorem Spans.join {l p r : ℕ} (a : Spans l p) (b : Spans p r) : Spans l r := by
  intro c s h k hs eq
  rcases le_total c (prob p) with t|t
  · exact a c s h t hs eq
  · exact b c s t k hs eq

structure Ready (b : Budget) (g : Spec) (vs : List Vertex) (fs : List String) : Prop where
  route : Routes b g
  angle : Compass.check g = true
  good : ∀ v ∈ vs, Accurate v.law ∧ Calibrated g v
  prices : ∀ f ∈ fs, feeZero g f = true
  next : chainTest (fun v w : Vertex => adjoining b v.law w.law) vs = true

namespace Ready
variable {b : Budget} {g : Spec} {vs : List Vertex} {fs : List String}
    {v w : Vertex} {f k : String}

theorem of_checks (a : geometry b g vs = true) (d : Compass.check g = true)
    (h : auditMesh g vs fs = true) : Ready b g vs fs := by
  obtain ⟨hw,hv,hf⟩ := mesh_test h
  have r := routes_of_tests a hw
  unfold geometry at a
  obtain ⟨z,e⟩ := Bool.and_eq_true _ _ |>.mp a
  have t := (Bool.and_eq_true _ _ |>.mp z).2
  exact ⟨r,d,fun v j => ⟨Model.accuracy (List.all_eq_true.mp t _ j),hv _ j⟩,hf,e⟩

theorem tail (a : Ready b g (v::w::vs) (f::k::fs)) : Ready b g (w::vs) (k::fs) := by
  have t := a.next
  rw [chainTest, Bool.and_eq_true] at t
  exact ⟨a.route,a.angle,fun y h => a.good _ (.tail _ h),fun y h => a.prices _ (.tail _ h),t.2⟩

theorem first {rule : Taper} (a : Ready b g (v::w::vs) (f::k::fs)) (l : EveryTilt v g f rule)
    (r : EveryTilt w g k rule) (e : Fence.protects v.law w.law g f k = true) :
    Spans v.law.bias w.law.bias := by
  intro c s hc hc' hs eq
  have t := a.next
  rw [chainTest, Bool.and_eq_true] at t
  have z := (Bool.and_eq_true ..).mp a.angle
  have hl := a.good v (.head _)
  have hr := a.good w (.tail _ (.head _))
  have cl : Certified g v f rule := ⟨hl.1,hl.2,a.prices f (.head _),l⟩
  have cr : Certified g w k rule := ⟨hr.1,hr.2,a.prices k (.tail _ (.head _)),r⟩
  obtain ⟨p⟩ := between_laws hl.1.law hr.1.law ((Bool.and_eq_true ..).mp t.1).1 hc hc' hs eq
  exact ⟨_,_,⟨g,b,a.route,z.1,z.2,rule⟩,⟨⟨v,w,f,k,cl,cr,t.1,e,p,eq⟩⟩⟩

#print axioms first
end Ready
end N18.Majority

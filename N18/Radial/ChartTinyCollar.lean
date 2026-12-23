import N18.Radial.ChartTinyTerms

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur Mesh Bank N18.Interpolation.LabelLaw.Ball.Offers


theorem Terms.Fits.charges {B : Panel} {G : Terms} {Q : Scenario}
    {v : Axis → ℝ} {W : ℝ} (h : G.Fits B Q v W) :
    Charges {x | x ∈ G.free B Q.T W ∧ Interior x.1.1}
      (fun i => Q.T.c*(G.lane B Q.T).vector G.l i) := by
  rw [← Lane.vector_scale]
  have g : Charges {x | x ∈ G.free B Q.T W ∧ Interior x.1.1}
      (fun i => G.h i * ((B.strip Q.T).weight * (Q.T.c*G.l - 0))) := by
    refine Charges.strip B.ring.C.straight B.ring.b (B.strip Q.T)
      (mul_nonneg Q.T.bias.1 G.hl) G.hh ?_
    rintro x ⟨hx,hr⟩
    unfold Terms.free at hx
    split at hx
    · contradiction
    have m := le_min_iff.mp hx.2.1.2
    refine ⟨x.1.1,⟨⟨hx.2.1.1,m.2⟩,hx.2.2⟩,B.sector.tag_eq Q.T hx,?_⟩
    rw [B.sector.tag_eq Q.T hx]
    exact h.feature _ hr ⟨⟨hx.2.1.1,m.1⟩,hx.2.2⟩
  rw [sub_zero] at g
  exact g

/-- A family of angular estimates covering each root up to the radius
left after the previous price comparisons. -/
structure Collar where
  n : ℕ
  width : Ring → ℝ
  entry : Panel → Terms

namespace Collar
variable (C : Collar)

def sweep (Q : Scenario) : Sweep Panel :=
  ⟨Panel.all C.n,fun B => (C.entry B).lane B Q.T⟩

def removed (Q : Scenario) :=
  {x | ∃ B ∈ Panel.all C.n, x ∈ (C.entry B).free B Q.T (C.width B.ring)}

def kept (Q : Scenario) :=
  {x | x ∈ Panel.near Q.T C.width ∧ x ∉ C.removed Q ∧ Interior x.1.1}

def grant (Q : Scenario) :=
  collect (Panel.all C.n) (fun B => ((C.sweep Q).line B).vector (C.entry B).l)

def Fits (Q : Scenario) (v : Axis → ℝ) :=
  ∀ B ∈ Panel.all C.n, (C.entry B).Fits B Q v (C.width B.ring)

theorem removed_meas (Q : Scenario) : MeasurableSet (C.removed Q) := by
  let F (B : Panel) := (C.entry B).free B Q.T (C.width B.ring)
  have g (l : List Panel) : MeasurableSet {x | ∃ B ∈ l, x ∈ F B} := by
    induction l with
    | nil => simp
    | cons B l ih =>
      have e : {x | ∃ j ∈ B::l, x ∈ F j} = F B ∪ {x | ∃ j ∈ l, x ∈ F j} := by
        ext x
        simp [or_and_right,exists_or]
      rw [e]
      exact ((C.entry B).free_meas B Q.T _).union ih
  exact g _

theorem removed_other (Q : Scenario) (x : Table) (h : x ∈ C.removed Q) : ¬primary x := by
  obtain ⟨B,_,hx⟩ := h
  exact (C.entry B).free_other B Q.T hx

variable {C} {Q : Scenario} {v : Axis → ℝ} (g : C.Fits Q v)
include g

theorem Fits.grants :
    Charges {x | x ∈ C.removed Q ∧ Interior x.1.1} (fun i => Q.T.c*C.grant Q i) := by
  unfold grant
  rw [← collect_scale]
  refine Charges.collect (A := fun B =>
    {x | x ∈ (C.entry B).free B Q.T (C.width B.ring) ∧ Interior x.1.1})
    _ ?_ (fun B h => (g B h).charges)
  rintro x ⟨⟨B,hB,hx⟩,hi⟩
  exact ⟨B,hB,hx,hi⟩

theorem Fits.cover :
    (C.sweep Q).Covers (C.kept Q) (Q.residual v) Q.T.c := by
  rintro x ⟨hn,nf,hi⟩
  obtain ⟨B,hB,hx⟩ := Panel.cover C.n hn
  exact ⟨B,hB,(g B hB).remaining hx hi (fun h => nf ⟨B,hB,h⟩)⟩

theorem Fits.close {A : Set Table} {K : Rates} (h : Obstruction K Q.f A)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hh : ∀ i j, partner i → partner j → K i j = 0)
    (near : ∀ x ∈ A, Interior x.1.1 → x ∈ Panel.near Q.T C.width)
    (hv : ∀ i, quote K (C.grant Q) i ≤ v i)
    {u : Axis → ℝ} (initial : (C.sweep Q).Ceiling K u)
    (finish : 0 < Q.T.c → ∃ p r z, (C.sweep Q).Final K u p r z) : False := by
  have ob := h.remove (D := {x | x ∈ C.removed Q ∧ Interior x.1.1}) hk hs hh Q.integ Q.nonneg (C.removed_meas Q) (C.removed_other Q)
    (fun _ _ hx hi => ⟨hx,hi⟩) Q.T.bias.1 g.grants hv
  have sub : ∀ x ∈ A \ C.removed Q, Interior x.1.1 → x ∈ C.kept Q :=
    fun x hx hi => ⟨near x hx.1 hi,hx.2,hi⟩
  rcases Q.T.bias.1.eq_or_lt with e|e
  · exact g.cover.balanced ob hk sub e.symm initial
  obtain ⟨p,r,z,test⟩ := finish e
  exact g.cover.reject ob hk sub e.le (Q.residual_int _) hs hh initial test

end Collar

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

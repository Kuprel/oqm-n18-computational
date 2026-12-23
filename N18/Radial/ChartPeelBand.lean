import N18.Radial.ChartPeelReduction
import N18.Radial.ChartTinyScenario
import N18.Radial.ChartTinyCell

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


variable (Q : Scenario) (B : Tiny.Panel) (v : Axis → ℝ)

def inside := {x : Table | Interior x.1.1}

def target (l u : ℝ) :=
  {x ∈ B.sector.area Q.T l u | Interior x.1.1 ∧ Q.f x ≤ bill mark v x}

theorem split (l t u : ℝ) {z w : Axis → ℝ}
    (a : Charges (target Q B v l t) z) (b : Charges (target Q B v t u) w) :
    Charges (target Q B v l u) (z+w) := by
  apply a.pair b
  rintro x ⟨⟨g,⟨p,q⟩,r⟩,i,h⟩
  rcases le_total ((B.strip Q.T).y x.1.1) t with s|s
  · exact Or.inl ⟨⟨g,⟨p,s⟩,r⟩,i,h⟩
  exact Or.inr ⟨⟨g,⟨s,q⟩,r⟩,i,h⟩

theorem narrow {l u a b : ℝ} {h : Axis → ℝ}
    (ab : a ≤ b) (hn : ∀ i, 0 ≤ h i)
    (cover : ∀ x ∈ target Q B v l u, (B.strip Q.T).y x.1.1 ∈ Icc a b ∧
      ∀ i, mark i x ≤ h i) :
    Charges (target Q B v l u) (fun i => h i * ((B.strip Q.T).weight * (b-a))) := by
  refine Charges.strip B.ring.C.straight B.ring.b (B.strip Q.T) ab hn ?_
  intro x hx
  obtain ⟨dist,t⟩ := cover x hx
  exact ⟨x.1.1,⟨dist,hx.1.2.2⟩,B.sector.tag_eq Q.T hx.1,t⟩

theorem skip {l u : ℝ}
    (empty : ∀ x ∈ B.sector.area Q.T l u, Interior x.1.1 → bill mark v x < Q.f x) :
    Charges (target Q B v l u) 0 := by
  intro i
  exact Major.none fun x hx => ((empty x hx.1 hx.2.1).not_ge hx.2.2).elim

def width (B : Tiny.Panel) := (B.ring.span : ℝ)

theorem panels (n : ℕ) (z : Tiny.Panel → Axis → ℝ)
    (charge : ∀ P ∈ Tiny.Panel.all n, Charges (target Q P v 0 (width P)) (z P)) :
    Charges (sublevel inside Q.f v) (fun i => ((Tiny.Panel.all n).map fun P => z P i).sum) := by
  intro i
  refine Major.list (S := fun P => target Q P v 0 (width P)) (c := fun P => z P i)
    (Tiny.Panel.all n) (fun P h => charge P h i) ?_
  intro x hx
  obtain ⟨P,hp,g⟩ := Tiny.Panel.cover n (Tiny.Panel.full Q.T x)
  exact ⟨P,hp,g,hx.1,hx.2⟩

theorem settle (u : Axis → ℝ) (n : ℕ)
    (final : ∀ P ∈ Tiny.Panel.all n, ∀ x ∈ target Q P v 0 (width P), bill mark u x ≤ Q.f x)
    (x : Table) (hr : Interior x.1.1) (hx : Q.f x ≤ bill mark v x) :
    bill mark u x ≤ Q.f x := by
  obtain ⟨P,hp,g⟩ := Tiny.Panel.cover n (Tiny.Panel.full Q.T x)
  exact final P hp x ⟨g,hr,hx⟩

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball

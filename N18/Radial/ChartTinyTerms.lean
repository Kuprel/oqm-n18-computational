import N18.Radial.ChartTinyScenario

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur Mesh Bank N18.Interpolation.LabelLaw.Ball.Offers


/-- Numerical parameters on a panel. A positive shift d and a
translation l of the radial origin serve different secondary labels. -/
structure Terms where
  h : Axis → ℝ
  a : ℝ
  L : ℝ
  l : ℝ
  d : ℝ
  u : ℝ
  hh : ∀ i, 0 ≤ h i
  ha : 0 < a
  hL : 0 ≤ L
  gap : L < 2*a
  hl : 0 ≤ l
  hd : 0 ≤ d
  hu : d ≤ u

namespace Terms
variable (G : Terms) (B : Panel) (T : Tilt)

def lane : Lane := ⟨B.strip T,B.ring.C.straight,B.ring.b,G.h,G.a,G.L,G.l,G.d,G.u,
  G.hh,G.ha,G.hL,G.gap,G.hl,G.hd,G.hu⟩

def free (W : ℝ) :=
  if (B.ring.C.straight,B.ring.b) = (true,true) then (∅ : Set Table)
  else B.sector.area T 0 (min W (T.c*G.l))

theorem free_meas (W : ℝ) : MeasurableSet (G.free B T W) := by
  unfold free
  split
  · exact MeasurableSet.empty
  exact B.sector.area_meas T _ _

theorem free_other {W : ℝ} {x : Table} (hx : x ∈ G.free B T W) : ¬primary x := by
  unfold free at hx
  split at hx
  · contradiction
  exact B.sector.other T hx (by assumption)

structure Fits (Q : Scenario) (v : Axis → ℝ) (W : ℝ) : Prop where
  start : (B.ring.C.straight,B.ring.b) = (true,true) → G.l = 0
  feature : ∀ Y, Interior Y → Y ∈ (B.strip Q.T).band 0 W →
    ∀ i, mark i (tag B.ring.C.straight B.ring.b Y) ≤ G.h i
  cost : ∀ Y, Interior Y → Y ∈ (B.strip Q.T).band 0 W →
    Q.T.c*G.l ≤ (B.strip Q.T).y Y →
    ∃ t ∈ Icc G.d G.u, net G.a G.L (Q.T.c*t) ((B.strip Q.T).y Y-Q.T.c*G.l) ≤
      Q.residual v (tag B.ring.C.straight B.ring.b Y)

variable {G B} {Q : Scenario} {v : Axis → ℝ} {W : ℝ}

theorem Fits.north (h : B.ring.C = .axis) (b : B.ring.b = true)
    (e : G.l = 0)
    (features : ∀ Y, Interior Y → Y ∈ (B.strip Q.T).band 0 W →
      ∀ i, mark i (northTag Y) ≤ G.h i)
    {A : ℝ} (hA : 0 ≤ A) (discount : G.a ≤ A*(1-4*Q.T.c))
    (data : ∀ Y, Interior Y → Y ∈ (B.strip Q.T).band 0 W →
      Q.T.tangent Y ∈ Icc G.d G.u ∧ bill mark v (northTag Y) ≤ G.L * Hats.height Y ∧
        ∀ j, A ≤ Q.T.rate .axis Y j Q.P Q.step) :
    G.Fits B Q v W := by
  refine ⟨fun _ => e,?_,?_⟩
  · intro Y hY a
    rw [h,b]
    exact features Y hY a
  intro Y hY a _
  obtain ⟨t,fee,rates⟩ := data Y hY a
  refine ⟨Q.T.tangent Y,t,?_⟩
  have g : (B.strip Q.T).y Y = Q.T.xi Y := by
    rw [show (B.strip Q.T).y Y = Q.T.radius B.ring.C Y from
      (B.sector.radius Q.T a.1.1).symm,h,Q.T.north_radius]
  rw [g,e,mul_zero,sub_zero,h,b]
  exact Q.north hY G.ha.le hA G.hL G.gap.le discount fee rates

theorem Fits.partner (other : (B.ring.C.straight,B.ring.b) ≠ (true,true))
    (zero : ∀ i, Tiny.partner i → v i = 0) (e : G.L = 0) (sep : G.d = 0 ∨ G.l = 0)
    (features : ∀ Y, Interior Y → Y ∈ (B.strip Q.T).band 0 W →
      ∀ i, mark i (tag B.ring.C.straight B.ring.b Y) ≤ G.h i)
    (data : ∀ Y, Interior Y → Y ∈ (B.strip Q.T).band 0 W →
      G.d-G.l ≤ Q.T.drift B.ring.C Y B.ring.b ∧
      ∀ j, G.a ≤ Q.T.rate B.ring.C Y j Q.P Q.step) :
    G.Fits B Q v W := by
  refine ⟨fun g => (other g).elim,features,?_⟩
  intro Y hY a y
  obtain ⟨shift,rates⟩ := data Y hY a
  refine ⟨G.d,⟨le_rfl,G.hu⟩,?_⟩
  have g : (B.strip Q.T).y Y = Q.T.radius B.ring.C Y := (B.sector.radius Q.T a.1.1).symm
  rw [e,g]
  exact Q.partner hY zero _ _ other G.ha.le G.hd sep shift (y.trans_eq g) rates

theorem Fits.remaining (h : G.Fits B Q v W) {x : Table}
    (hx : x ∈ B.sector.area Q.T 0 W) (hR : Interior x.1.1)
    (notFree : x ∉ G.free B Q.T W) :
    x ∈ (G.lane B Q.T).sites (Q.residual v) Q.T.c := by
  have y : Q.T.c*G.l ≤ (B.strip Q.T).y x.1.1 := by
    by_cases e : (B.ring.C.straight,B.ring.b) = (true,true)
    · rw [h.start e,mul_zero]
      exact hx.2.1.1
    by_contra! g
    apply notFree
    rw [free,if_neg e]
    exact ⟨hx.1,⟨hx.2.1.1,le_min hx.2.1.2 g.le⟩,hx.2.2⟩
  have a := B.sector.tag_eq Q.T hx
  refine ⟨x.1.1,a,hx.2.2,y,?_,?_⟩
  · rw [a]
    exact h.feature _ hR hx.2
  have e := h.cost _ hR hx.2 y
  rw [show x = tag B.ring.C.straight B.ring.b x.1.1 from a]
  exact e

end Terms

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

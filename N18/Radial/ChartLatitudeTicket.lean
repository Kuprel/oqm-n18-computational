import N18.Radial.ChartLatitudeAligned

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Aligned
open Box Mesh Chart.Lattice Chart.North Fast.Refine First First.Rules

structure Ticket (ps : List Offers.Patch) (r : ℝ) (F : Field) : Prop where
  checked : ∃ (L : Layout) (s n depth : ℕ) (a : Fin 13 → ℝ) (H : Fast.Cache 13 Fast.Word)
    (X : Base.Data L) (V : ByRule.Rule n) (A : Fixed.ArrayK),
    (∀ i, L.dy i ≤ rad s) ∧ Pay.Matrix A r ps ∧ Base.Lower L (Base.read L X) F ∧
    Ground L a F ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, (H.get i).interval.Holds (a i)) ∧
    Pays V ∧ verify s L X H V A depth = true

theorem Ticket.apply {ps : List Offers.Patch} {r : ℝ} {F : Field} {d : Table → ℝ} {E : Set Frame}
    (v : Ticket ps r F) (M : Model ps r d F) (hE : Shape E) : Offers.meets r ps d E := by
  obtain ⟨L,s,n,depth,a,H,X,V,A,hs,h,hl,hg,ha,he,hp,hv⟩ := v.checked
  exact verified hp hs h hl hg ha he hv M hE

variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {L : Layout} {s n depth : ℕ}
    {V : ByRule.Rule n}

def check (L : Layout) (B : Chart.Series.Block) (u : Chart.Series.Cell) (s depth : ℕ)
    (V : ByRule.Rule n) :=
  let X := North.compute L (Batch.outerEngine.formula B) (Fixed.Series.stride B) u
  verify s L X (baseLine u.bias.1) V (Tiny.sparse (outerRates u.bias.1 u.bias.2)) depth

def Closed (B : Chart.Series.Block) (u : Chart.Series.Cell) :=
  Fixed.Series.limits B = true ∧
    ∃ (L : Layout) (s n depth : ℕ) (V : ByRule.Rule n),
      (∀ i, L.dy i ≤ rad s) ∧ Pays V ∧ check L B u s depth V = true

theorem check_ok (hv : Pays V) (hs : ∀ i, L.dy i ≤ rad s) (hl : Fixed.Series.limits B = true)
    (h : check L B u s depth V = true) : Closed B u := ⟨hl,L,s,n,depth,V,hs,hv,h⟩

theorem outer_ticket {p t : ℝ} (hp : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (h : Closed B u) :
    Ticket Offers.outerPairs (bias p/(7/100)) (surface wide (7/100) (bias p) t) := by
  obtain ⟨hl,L,s,n,depth,V,hs,hpays,hv⟩ := h
  let F := Batch.outerEngine.formula B
  let S := Fixed.Series.stride B
  have f : F.Holds u Records.outer (7/100) Offers.outerPairs := Batch.Engine.outer.formula_ok hr
  have e := Fixed.Series.stride_ok hl hr
  have hc := bias_between place e
  refine ⟨L,s,n,depth,(fun _ => 157/100*rad u.bias.1),baseLine u.bias.1,North.compute L F S u,V,_,
    hs,Tiny.sparse_ok (outerRates_ok hc) Tiny.source_outer,?_,outer_ground hp.1 hp.2 ht hc.1,?_,baseLine_ok _,hpays,hv⟩
  · obtain ⟨x,y,ax,ay,_,eq⟩ := place.applies ht wide (((7/100 : ℚ)) : ℝ)
    norm_num at eq
    rw [North.compute_ok,← eq]
    have j := box_lower (L:=L) wide_match (by norm_num) f e ax ay
    norm_num at j
    exact j
  · intro i
    unfold rad
    positivity

theorem paid {p t : ℝ} {E : Set Frame} (h₀ : 1/2 ≤ p)
    (hp : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t) (hr : Chart.Series.Range u B)
    (h : Closed B u) (he : Shape E) : Bridge.paid h₀ hp.2 ht E :=
  Bridge.paid_of_meets he.1 ((outer_ticket hp ht place hr h).apply (outer_model h₀ hp.2 ht) he)

end Chart.Latitude.Aligned
end
end N18.Interpolation.LabelLaw.Ball

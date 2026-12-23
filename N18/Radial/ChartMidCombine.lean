import N18.Radial.ChartMidBill

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Prices

variable {w : Site} {Ω : Set (V 89)} {s b : Bool} {E F H : Set Frame} {Q P : Quad 89}

theorem empty (w : Site) (Ω : Set (V 89)) (s b : Bool) :
    Prices w Ω s b ∅ (Quad.zero 89) := by
  intro p _ _
  rw [setIntegral_empty,Quad.zero_value]

theorem weaken (h : Prices w Ω s b E Q) (hw : w.Valid)
    (h₁ : F ≤ᵐ[uniform] E) : Prices w Ω s b F Q := by
  intro p hz hp
  exact (setIntegral_mono_set (Site.pay_frame hw p s b).integrableOn
    (ae_of_all _ fun _ => w.pay_nonneg p _) h₁).trans (h p hz hp)

theorem join (h : Prices w Ω s b E Q) (k : Prices w Ω s b F P) (hw : w.Valid)
    (hf : MeasurableSet F) : Prices w Ω s b (E ∪ F) (Q.add P) := by
  intro p hz hp
  have hi := Site.pay_frame hw p s b
  rw [← Set.sdiff_union_self, setIntegral_union disjoint_sdiff_left hf hi.integrableOn
    hi.integrableOn,Quad.add_value]
  have t : E \ F ≤ᵐ[uniform] E := ae_of_all _ fun _ hr => hr.1
  exact add_le_add (h.weaken hw t p hz hp) (k p hz hp)

theorem combine (h : Prices w Ω s b E Q) (k : Prices w Ω s b F P) (hw : w.Valid)
    (hf : MeasurableSet F) (he : H ⊆ E ∪ F) :
    Prices w Ω s b H (Q.add P) :=
  (h.join k hw hf).weaken hw (ae_of_all _ fun _ h => he h)

def sum4 (R : Bool → Bool → Quad 89) :=
  ((R true true).add (R false true)).add ((R true false).add (R false false))

theorem all {R : Bool → Bool → Quad 89} (hw : w.Valid)
    (h : ∀ s b, Prices w Ω s b Set.univ (R s b)) (p : V 89) (hz : p ∈ Ω) (hp : p 0 = -1) :
    hinge tableLaw (fun x => Shells.inner (expanded vector w.due x) p) ≤ (sum4 R).value p := by
  change (∫ x, w.pay p x ∂tableLaw) ≤ _
  rw [four (Site.pay_int hw _),sum4,Quad.add_value,Quad.add_value,Quad.add_value]
  have g (s b) := h s b p hz hp
  simp only [setIntegral_univ] at g
  exact add_le_add (add_le_add (g true true) (g false true))
    (add_le_add (g true false) (g false false))

end Prices

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

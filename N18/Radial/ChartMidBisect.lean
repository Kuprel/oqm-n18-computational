import N18.Radial.ChartMidSelector

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Pane
open Real

def lower (P : Pane) (across : Bool) : Pane :=
  if across then ⟨P.a,P.x,P.c,P.d⟩ else ⟨P.a,P.b,P.c,P.y⟩

def upper (P : Pane) (across : Bool) : Pane :=
  if across then ⟨P.x,P.b,P.c,P.d⟩ else ⟨P.a,P.b,P.y,P.d⟩

variable {P : Pane}

theorem parts (h : P.Good) (k : Bool) :
    (P.lower k).Good ∧ (P.upper k).Good := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  cases k <;> simp only [lower,upper,Bool.false_eq_true,if_false,if_true,x,y] <;>
    constructor <;> constructor <;> linarith

theorem halve (P : Pane) (k : Bool) :
    (P.lower k).area = P.area/2 ∧ (P.upper k).area = P.area/2 := by
  cases k <;> simp only [lower,upper,Bool.false_eq_true,if_false,if_true,x,y,area] <;>
    constructor <;> ring

theorem separate (P : Pane) (k : Bool) :
    Disjoint (P.lower k).region (P.upper k).region := by
  rw [Set.disjoint_left]
  intro R h₀ h₁
  cases k
  · exact not_lt.mpr h₀.2.2 h₁.2.1
  · exact not_lt.mpr h₀.1.2 h₁.1.1

theorem reunion (h : P.Good) (k : Bool) :
    (P.lower k).region ∪ (P.upper k).region = P.region := by
  cases k
  · have e : Ioc P.c P.y ∪ Ioc P.y P.d = Ioc P.c P.d :=
      Ioc_union_Ioc_eq_Ioc (by unfold y; linarith [h.run]) (by unfold y; linarith [h.run])
    simp only [region,box,lower,upper,Bool.false_eq_true,if_false,
      ← Set.preimage_union,← Set.prod_union,e]
  · have t : Ioc (sin P.a) (sin P.x) ∪ Ioc (sin P.x) (sin P.b) =
        Ioc (sin P.a) (sin P.b) :=
      Ioc_union_Ioc_eq_Ioc (parts h true).1.lat.mono (parts h true).2.lat.mono
    simp only [region,box,lower,upper,if_true,← Set.preimage_union,← Set.union_prod,t]

end Pane

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

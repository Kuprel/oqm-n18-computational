import N18.Radial.ChartTwinExtra

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Bank Chart.Lattice
open N18.Interpolation.LabelLaw.Ball.Offers (Patch lowPairs)


def Context.check (C : Context) :=
  C.restricted && decide (0 ≤ C.margin) && C.idleTest && oneTest C &&
    (if C.s then C.ordinaryTest else Twin.extraTest C)

theorem Context.check_ok {C : Context} (e : C.check = true) : C.Passed := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨a,m⟩,l⟩,v⟩,h⟩ := e
  obtain ⟨p,q,r,_⟩ := of_decide_eq_true a
  have d : (C.d:ℝ) ∈ Ico (0:ℝ) 1 :=
    ⟨by exact_mod_cast p,by exact_mod_cast (lt_of_le_of_lt q (by norm_num : (7/100:ℚ) < 1))⟩
  refine ⟨idleTest_ok l,oneTest_ok d m r v,?_⟩
  cases b : C.s with
  | true =>
    rw [if_pos b] at h
    exact ordinaryTest_ok a b h
  | false =>
    rw [if_neg (by simp [b])] at h
    exact Twin.extraTest_ok a b h

theorem inspect_ok {p q : Ball.Data} {d : ℚ} {ps : List Patch}
    (h : inspectAll p q d ps Context.check = true) : Covers p q d ps :=
  fun s b i => Context.check_ok (test_of_all h s b i)

open N18.Interpolation.LabelLaw.Ball.Offers (highPairs outerPairs)

def fullCheck :=
  inspectAll Records.low Records.high (3/50) highPairs Context.check &&
  inspectAll Records.polar Records.high (3/50) highPairs Context.check &&
  inspectAll Records.low Records.outer (7/100) outerPairs Context.check &&
  inspectAll Records.polar Records.outer (7/100) outerPairs Context.check

theorem fullCheck_ok (h : fullCheck = true) (u : Chart.Series.Cell) :
    Covers (source u) Records.high (3/50) highPairs ∧
    Covers (source u) Records.outer (7/100) outerPairs := by
  simp only [fullCheck,Bool.and_eq_true] at h
  rw [source]
  split
  · exact ⟨inspect_ok h.1.1.2,inspect_ok h.2⟩
  · exact ⟨inspect_ok h.1.1.1,inspect_ok h.1.2⟩

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

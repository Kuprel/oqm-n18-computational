import N18.Radial.ChartTinyCoast

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

def targets (L U : ℚ) (G : Guide) :=
  decide (0 < G.r ∧ G.r ≤ 7/1000 ∧
    (0 ≤ G.floor ∧ G.floor ≤ L) ∧
    (0 ≤ G.discount ∧ G.discount ≤ 1-U) ∧
    (0 ≤ G.low ∧ G.low*(107/100) ≤ 1-U/(7/100)) ∧
    (0 ≤ G.high ∧ 1-L/(7/100) ≤ G.high*(93/100)))

def check (L U : ℚ) (J : Job) :=
  targets L U J.G && FastCheck.evaluate Records.outer outerPairs (L/(7/100)) (U/(7/100)) J

theorem outer_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) (hp' : 53/100 ≤ p)
    {L U : ℚ} {J : Job} (h : check L U J = true)
    (hc : bias p ∈ Icc (L:ℝ) U) (hb : 1-(J.G.r:ℝ)^2/2 ≤ t)
    {E : Set Frame} (he : Shape E) : Bridge.paid hp hq ht E := by
  obtain ⟨hv,h⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨a,b,c,d,f,g⟩ := of_decide_eq_true hv
  let Q := Scenario.outer hp ht hq
  have hu : J.G.Valid Q := valid (G := J.G) (L := L) (U := U) rfl hc ⟨a,b⟩ hb c d f g
  have hr : Bridge.t p ∈ Icc ((L/(7/100):ℚ):ℝ) ((U/(7/100):ℚ):ℝ) := by
    unfold bias at hc
    rw [Bridge.t]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  obtain ⟨K,hs,hk,test⟩ := exclude (Q := Q)
    (ps := outerPairs) (J := J) h hu (north hp hq ht hp')
    ((Bridge.needed_covariant hp hq).meas _) hr (Bank.both_nn (Bridge.bounds hp hq)
      ((Bool.and_eq_true _ _).mp outer_check).1)
  exact by_trim_outer hp hq ht hs hk test he

end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

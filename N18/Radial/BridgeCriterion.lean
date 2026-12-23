import N18.Radial.BridgePrices

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)

def Budgets : Prop :=
  ∀ u, ∀ E : Set Frame, MeasurableSet E →
    budget p (Node.coord E) (needed h hq u) ≤
      ∫ R in E, needed h hq u (northTag R) ∂uniform

def excess (u : Direction) (E : Set Frame) (x : Table) : ℝ :=
  quoteAt p (Node.coord E) x - needed h hq u x

theorem excess_int (u : Direction) (E : Set Frame) :
    Integrable (excess h hq u E) tableLaw :=
  (quote_int h hq E).sub (needed_int h hq u)

theorem excess_le (u : Direction) {A : Set Table} (hA : MeasurableSet A) :
    ((∫ x in A ×ˢ A, plan p x ∂reference) ≤ ∫ x in A, needed h hq u x ∂tableLaw) ↔
    (∫ x in A, excess h hq u (northTag ⁻¹' A) x ∂tableLaw) ≤ 0 := by
  unfold excess
  rw [trapped_eq h hq hA,integral_sub (quote_int h hq _).integrableOn
    (needed_int h hq u).integrableOn,sub_nonpos]

theorem budget_eq (u : Direction) (E : Set Frame) :
    score E (excess h hq u E) =
    budget p (Node.coord E) (needed h hq u) -
      ∫ R in E, needed h hq u (northTag R) ∂uniform := by
  unfold score excess
  rw [integral_sub (north_int (quote_int h hq E)).integrableOn
    (north_int (needed_int h hq u)).integrableOn,self_eq]
  unfold budget rest
  ring

theorem budgets_iff : Cuts h hq ↔ Budgets h hq := by
  constructor
  · intro c u E hE
    have hi := excess_int h hq u E
    obtain ⟨A,hA,he,ha⟩ := best_attained hE hi
    have r := (excess_le h hq u hA).mp (c u A hA)
    rw [he,ha,best_score hE hi,budget_eq,sub_nonpos] at r
    exact r
  · intro c u A hA
    have hm : MeasurableSet (northTag ⁻¹' A) := (tag_meas true true) hA
    have hi := excess_int h hq u (northTag ⁻¹' A)
    rw [excess_le h hq u hA]
    refine (best_bound hA hi).trans ?_
    rw [best_score hm hi,budget_eq,sub_nonpos]
    exact c u _ hm

def Prices : Prop :=
  ∀ (u : Direction) (M : Vector9), InBox M → ∀ ε : ℝ, 0 < ε →
    ∃ v : Vector9,
      budget p (spread M) (needed h hq u) ≤
      pairing v M - rebate v (fun R => needed h hq u (northTag R)) + ε

theorem of_prices (hp : Prices h hq) : Budgets h hq := by
  intro u E hE
  rw [budget_congr p _ (agrees E)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨v,hv⟩ := hp u (collect E) (collect_box hE) ε hε
  exact hv.trans (add_le_add (support_cost v hE
    (north_int (needed_int h hq u))) le_rfl)

theorem projective_of_prices (hp : Prices h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((budgets_iff h hq).mpr (of_prices h hq hp))

end Bridge

end
end N18.Interpolation.LabelLaw.Ball

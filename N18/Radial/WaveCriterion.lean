import N18.Radial.WaveSupport
import N18.Radial.WaveBudget

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

theorem quadratic_congr {ps : List Patch} (hp : ps.all fits = true)
    (k : Bool) {M N : Moments} (h : supported M N) :
    quadratic k M ps = quadratic k N ps := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    have hf := of_decide_eq_true hp.1
    obtain ⟨i,hi⟩ := hf.1
    have hm : M q.u = N q.u := hi ▸ h i
    simp only [quadratic,ih hp.2]
    split
    · rename_i he
      obtain ⟨j,hj⟩ := hf.2 he
      have hn : M q.v = N q.v := hj ▸ h j
      simp only [Patch.square,hm,hn]
    · rfl

theorem budget_congr (p : ℝ) (d : Table → ℝ) {M N : Moments} (h : supported M N) :
    budget p M d = budget p N d := by
  simp only [budget,rest,price_on_grid p h,selfPrice,
    quadratic_congr small_grid true h,quadratic_congr large_grid false h]

def spread (M : Vector9) (q : Node) : Fin 7 → ℝ :=
  if h : ∃ i, nodes i = q then M h.choose else 0

theorem unique_node : ∀ i j, nodes i = nodes j → i = j := by decide +kernel

theorem agrees (E : Set Frame) : supported (Node.coord E) (spread (collect E)) := by
  intro i
  have he : ∃ j, nodes j = nodes i := ⟨i,rfl⟩
  rw [spread,dif_pos he,unique_node _ i he.choose_spec]
  rfl

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)

/-- This condition has no quantifier over sets of tables. Both M and v
are nine rows of seven real numbers. -/
def Prices : Prop :=
  ∀ (u : Direction) (M : Vector9), InBox M → ∀ ε : ℝ, 0 < ε →
    ∃ v : Vector9,
      budget p (spread M) (required h hq u) ≤
      pairing v M - rebate v (fun R => required h hq u (northTag R)) + ε

theorem of_prices (hp : Prices h hq) : Budgets h hq := by
  intro u E hE
  rw [budget_congr p _ (agrees E)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨v,hv⟩ := hp u (collect E) (collect_box hE) ε hε
  exact hv.trans (add_le_add (support_cost v hE
    (north_int (demand_integrable h hq u))) le_rfl)

theorem projective_of_prices (hp : Prices h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_budgets h hq (of_prices h hq hp)

end Offers

end
end N18.Interpolation.LabelLaw.Ball

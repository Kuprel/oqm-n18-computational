import N18.Radial.ChartFirstInlandTerminal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Shallow
open Mesh Mosaic Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The source-300 rows partition the bias range into separate runs of
linear tilt cells. Their identifiers use a shared offset across rows. -/
def accepts (w : Mosaic.Row) : Bool :=
  if w.source = 300 then
    decide (w.kind = 0 ∧ 997500000000 ≤ w.a ∧ w.mode = true) &&
      w.runs.all fun u => decide (10000000 ≤ u.l ∧ u.r ≤ 600000000 ∧ u.start+u.n ≤ 3506)
  else true

theorem checked : (sheets true).all (fun z => z.rows.all accepts) = true := by
  decide +kernel

def Covers : Prop :=
  ∀ z ∈ sheets true, ∀ w ∈ z.rows, w.source = 300 →
    ∀ u ∈ w.runs, ∀ k < u.n, u.start+k < 3506 ∧
    ∀ {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
      (ht : t ∈ Icc (0:ℝ) 1), InCell w u k t (2*p-1) → Shape E → Offers.paid hp hq ht E

theorem close (d : Done 997500 1000000 1000 60000) : Covers := by
  intro z hz w hw e u hu k hk
  have v := List.all_eq_true.mp (List.all_eq_true.mp checked _ hz) w hw
  rw [accepts,if_pos e] at v
  obtain ⟨v,r⟩ := (Bool.and_eq_true ..).mp v
  obtain ⟨e,a,_⟩ := of_decide_eq_true v
  obtain ⟨h₁,h₂,hn⟩ := of_decide_eq_true (List.all_eq_true.mp r _ hu)
  refine ⟨by omega,?_⟩
  intro p t E hp hq ht ha he
  have tl : 997500000000 ≤ edge w u k := by
    unfold edge
    split
    · exact a
    rw [if_neg hk.ne,e]
    simp only [show ¬(0:ℕ) = 1 by decide,show ¬(0:ℕ) = 2 by decide,if_false]
    exact Nat.le_trans a (Nat.le_add_right ..)
  have tx := ha.1.1
  have hc := ha.2
  have tl' : (997500000000:ℝ) ≤ edge w u k := by exact_mod_cast tl
  have l' : (10000000:ℝ) ≤ u.l := by exact_mod_cast h₁
  have r' : (u.r:ℝ) ≤ 600000000 := by exact_mod_cast h₂
  unfold tiltUnit at tx
  unfold biasUnit at hc
  refine d hp hq ht ⟨⟨?_,by simpa [rad] using ht.2⟩,Or.inr rfl⟩ ?_ he
  · norm_num [rad]; linarith only [tx,tl']
  · constructor <;> norm_num [bias,rad] <;> linarith only [hc.1,hc.2,l',r']

end Chart.First.Inland.Shallow
end
end N18.Interpolation.LabelLaw.Ball

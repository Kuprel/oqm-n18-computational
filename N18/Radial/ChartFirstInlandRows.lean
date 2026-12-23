import N18.Radial.ChartFirstInlandShallow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Shallow
open Mesh Mosaic Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def Rows (a : ℕ) : Prop :=
  ∀ z ∈ sheets true, ∀ w ∈ z.rows, w.source = 300 → a * 1000000 ≤ w.a →
    ∀ u ∈ w.runs, ∀ k < u.n, u.start+k < 3506 ∧
    ∀ {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
      (ht : t ∈ Icc (0:ℝ) 1), InCell w u k t (2*p-1) → Shape E → Offers.paid hp hq ht E

theorem untilTilt {a : ℕ} (d : Done a 1000000 1000 60000) : Rows a := by
  intro z hz w hw e hmin u hu k hk
  have v := List.all_eq_true.mp (List.all_eq_true.mp checked _ hz) w hw
  rw [accepts,if_pos e] at v
  obtain ⟨v,r⟩ := (Bool.and_eq_true ..).mp v
  obtain ⟨e,_,_⟩ := of_decide_eq_true v
  obtain ⟨h₁,h₂,hn⟩ := of_decide_eq_true (List.all_eq_true.mp r _ hu)
  refine ⟨by omega,?_⟩
  intro p t E hp hq ht ha he
  have tl : a*1000000 ≤ edge w u k := by
    unfold edge
    split
    · exact hmin
    rw [if_neg hk.ne,e]
    simp only [show ¬(0:ℕ) = 1 by decide,show ¬(0:ℕ) = 2 by decide,if_false]
    exact Nat.le_trans hmin (Nat.le_add_right ..)
  have tx := ha.1.1
  have hc := ha.2
  have tl' : (a:ℝ)*1000000 ≤ edge w u k := by exact_mod_cast tl
  have l' : (10000000:ℝ) ≤ u.l := by exact_mod_cast h₁
  have r' : (u.r:ℝ) ≤ 600000000 := by exact_mod_cast h₂
  unfold tiltUnit at tx
  unfold biasUnit at hc
  refine d hp hq ht ⟨⟨?_,by simpa [rad] using ht.2⟩,Or.inr rfl⟩ ?_ he
  · unfold rad; linarith only [tx,tl']
  · constructor <;> norm_num [bias,rad] <;> linarith only [hc.1,hc.2,l',r']

end Chart.First.Inland.Shallow
end
end N18.Interpolation.LabelLaw.Ball

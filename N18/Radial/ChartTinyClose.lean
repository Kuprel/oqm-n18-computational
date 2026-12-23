import N18.Radial.ChartTinySweep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Bank


namespace Sweep
variable {I : Type} (S : Sweep I) (K : Rates)

/-- The price cap obtained by a strict comparison can be reduced any
finite number of times using the sublevel widths of the current cap. -/
inductive Ceiling : (Axis → ℝ) → Prop
  | first {v : Axis → ℝ} (pos : ∀ i, 0 < v i)
      (row : ∀ i, quote K (S.force v) i < v i) : Ceiling v
  | trim {v w : Axis → ℝ} (fromCap : Ceiling v)
      (nn : ∀ i, 0 ≤ w i)
      (row : ∀ i, min (v i) (quote K (S.step v) i) ≤ w i) : Ceiling w

structure Final (v p r : Axis → ℝ) (z : I → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  nonneg : ∀ i, 0 ≤ r i
  strict : ∀ i, ¬partner i → 0 < r i
  permit : ∀ j ∈ S.nodes, (S.line j).Permit v ((S.line j).width v) (z j)
  amount : ∀ i, S.estimate p z i ≤ r i
  row : ∀ i, quote K r i ≤ p i

variable {S K} {v p r : Axis → ℝ} {z : I → ℝ}

theorem Ceiling.nn (h : S.Ceiling K v) : ∀ i, 0 ≤ v i := by
  cases h with
  | first g _ => exact fun _ => (g _).le
  | trim _ g _ => exact g

variable {A D : Set Table} {f : Table → ℝ} {c : ℝ}
    (cover : S.Covers D f c) (h : Obstruction K f A)
    (hk : ∀ i j, 0 ≤ K i j)
    (inside : ∀ x ∈ A, Mesh.Interior x.1.1 → x ∈ D)
include cover h hk inside

theorem Covers.ceiling (hc : 0 ≤ c) (cert : S.Ceiling K v) :
    ∀ i, quote K (masses A) i ≤ c*v i := by
  induction cert with
  | @first v pos row =>
    refine h.forced hk inside pos hc row fun t ht => ?_
    refine cover.force (fun _ hx => hx.1) hc ht.le (fun i => (pos i).le) ?_
    exact fun x hx => hx.2.trans_eq (bill_scale v x t)
  | @trim v w old nn row ih =>
    intro i
    rcases hc.eq_or_lt with e|e
    · rw [← e,zero_mul]
      simpa only [← e,zero_mul] using ih i
    have m : Charges (sublevel D f (fun i => c*v i)) (fun i => c*S.step v i) :=
      cover.step (fun _ hx => hx.1) e old.nn (fun x hx => hx.2.trans_eq (bill_scale v x c))
    have b := h.charges hk inside ih m i
    rw [quote_scale] at b
    rcases le_total (v i) (quote K (S.step v) i) with a|a
    · exact (ih i).trans (mul_le_mul_of_nonneg_left ((min_eq_left a).ge.trans (row i)) hc)
    exact b.trans (mul_le_mul_of_nonneg_left ((min_eq_right a).ge.trans (row i)) hc)

theorem Covers.balanced (hc : c = 0) (bound : S.Ceiling K v) : False := by
  have g := cover.ceiling h hk inside hc.ge bound
  obtain ⟨i,hi⟩ := h.nonzero (fun x hx hR => cover.nn hc.ge x (inside x hx hR))
  exact hi.not_ge (by simpa only [hc,zero_mul] using g i)

theorem Covers.reject (hc : 0 ≤ c) (hi : Integrable f tableLaw)
    (hs : ∀ i j, K i j = K j i) (hh : ∀ i j, partner i → partner j → K i j = 0)
    (bound : S.Ceiling K v) (check : S.Final K v p r z) : False := by
  rcases hc.eq_or_lt with e|e
  · exact cover.balanced h hk inside e.symm bound
  have cap := cover.ceiling h hk inside hc bound
  let E := sublevel D f (fun i => c*v i)
  have sub : ∀ x ∈ A, Mesh.Interior x.1.1 → x ∈ E :=
    fun x hx hR => ⟨inside x hx hR,h.restrictTo cap hx⟩
  have active : ∀ x ∈ E, f x ≤ c*bill mark v x :=
    fun x hx => hx.2.trans_eq (bill_scale v x c)
  have fee := cover.rating (fun _ hx => hx.1) e bound.nn active check.pos check.permit
  exact h.rated hk hs hh check.pos check.nonneg check.strict check.row hi sub
    (fun i _ => cap i) (fee.widen check.pos check.amount)

end Sweep

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

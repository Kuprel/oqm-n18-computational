import N18.Radial.ChartTinyFinals

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


variable {S : Ring → Strip} {A : Set Table} {d : Table → ℝ} {vs : List Batch}
  {K : Rates} {U : Cells} {p c : Vector}

def cost (p : Vector) (d : Table → ℝ) (i : Axis) (x : Table) :=
  Cap.cost unit d i x / Pole.flat p i

theorem cost_paid (hp : ∀ i, 0 < Pole.flat p i) {x : Table} (h : 0 ≤ d x) :
    (∑ i, Pole.flat p i * cost p d i x) ≤ d x := by
  have u := Cap.cost_sum unit x h
  simp only [cost,mul_div_cancel₀ _ (hp _).ne']
  simpa only [Pole.flat,unit,Rat.cast_one,one_mul] using u

theorem compensated {k : Axis} {a r : ℝ}
    (v : Allows (area S vs) d k (a*Pole.flat p k) (Pole.spread c k) r)
    (hd : Measurable d) (hi : Integrable d tableLaw) (hp : 0 < Pole.flat p k)
    (hc : Cap.twin (masses A) k ≤ Pole.spread c k)
    (site : ∀ᵐ x ∂tableLaw.restrict A, x ∈ area S vs) :
    2*(a*Cap.twin (masses A) k - ∫ x in A, cost p d k x ∂tableLaw) ≤ Pole.flat p k*r*a^2 := by
  obtain ⟨z,hz,h⟩ := v
  have f := (Cap.mid_int k).const_mul z
  have j := Cap.cost_int unit_pos hd hi k
  have b := h.integral (f.sub j).integrableOn site
  unfold Cap.bonus at b
  rw [integral_sub f.integrableOn j.integrableOn,integral_const_mul,Cap.mid_total] at b
  unfold cost
  rw [integral_div]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, mul_comm (Pole.flat p k) 2, mul_assoc, mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith only [b,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hz)]

theorem Survey.close (g : Survey S A d vs) (v : finish U p c vs = true)
    (ha : Obstruction K d A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits U K)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (hn : ∀ᵐ x ∂tableLaw.restrict A, 0 ≤ d x)
    (hc : ∀ i, Cap.twin (masses A) i ≤ Pole.spread c i) : False := by
  let r := amounts c p vs
  have hv (i : KeyId) : 0 < p i ∧ 0 < r i ∧ prices U r i ≤ p i :=
    of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true ..).mp v).2 i (List.mem_finRange i))
  have hp (i : Axis) : 0 < Pole.flat p i := by rw [Pole.flat]; exact_mod_cast (hv i.1).1
  have hr (i : Axis) : 0 < Pole.spread r i :=
    mul_pos (mean_pos _) (by exact_mod_cast (hv i.1).2.1)
  have hrow (i : Axis) : quote K (Pole.spread r) i ≤ Pole.flat p i := by
    refine (Pole.row h r i).trans ?_
    rw [Pole.flat,Pole.flat]
    exact_mod_cast (hv i.1).2.2
  have j (i : Axis) : Integrable (cost p d i) tableLaw :=
    (Cap.cost_int unit_pos hd hi i).div_const _
  refine Cap.paired ha hu hk hs hp hr hrow hc j hi (hn.mono (fun x hx => cost_paid hp hx)) ?_
  intro i a _ _
  rw [show r = amounts c p vs from rfl,amount_eq]
  exact compensated (aggregate g.good ((Bool.and_eq_true ..).mp v).1 i (a*Pole.flat p i))
    hd hi (hp i) (hc i) g.site

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyJoint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole

variable {S : Ring → Strip} {d : Table → ℝ} {A : Set Table}
    {vs : List Batch} {w p c : Vector} {K : Rates} {U : Cells}

def testShared (U : Cells) (p w c : Vector) (vs : List Batch) :=
  let b := changeScale w vs
  let r := amounts c p b
  let f := prices U r
  b.all (fun v => verify c v.2) &&
    (List.finRange 22).all fun i => decide (0 < p i ∧ 0 < w i ∧ 0 < r i ∧ f i ≤ joint p w i)

theorem Survey.shared (g : Survey S A d vs) (v : testShared U p w c vs = true)
    (ha : Obstruction K d A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits U K)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (hn : ∀ {R : Frame}, Interior R → ∀ s b, 0 ≤ d (tag s b R))
    (hc : ∀ i, Cap.twin (masses A) i ≤ Pole.spread c i) : False := by
  let b := changeScale w vs
  let r := amounts c p b
  have hv (i : KeyId) : 0 < p i ∧ 0 < w i ∧ 0 < r i ∧ prices U r i ≤ joint p w i :=
    of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true ..).mp v).2 i (List.mem_finRange i))
  have hp (i : Axis) : 0 < Pole.flat p i := by rw [Pole.flat]; exact_mod_cast (hv i.1).1
  have hw (i : Axis) : 0 < Pole.flat w i := by rw [Pole.flat]; exact_mod_cast (hv i.1).2.1
  have hj (i : Axis) : 0 < Pole.flat (joint p w) i := by
    simp only [Pole.flat,joint,cache_eq,Rat.cast_mul]; exact mul_pos (hp i) (hw i)
  have g' := g.exchange hw hn
  have hr (i : Axis) : 0 < Pole.spread r i :=
    mul_pos (mean_pos _) (by exact_mod_cast (hv i.1).2.2.1)
  have hrow (i : Axis) : quote K (Pole.spread r) i ≤ Pole.flat (joint p w) i := by
    refine (Pole.row h r i).trans ?_
    rw [Pole.flat,Pole.flat]
    exact_mod_cast (hv i.1).2.2.2
  have hm := rescale_meas w hd
  have ht := rescale_int hw hd hi
  have j (i : Axis) : Integrable (cost p (rescale w d) i) tableLaw :=
    (Cap.cost_int unit_pos hm ht i).div_const _
  refine Cap.paired ha hu hk hs hj hr hrow hc j hi ?_ ?_
  · filter_upwards [ae_restrict_of_ae Mesh.almost] with x hx
    exact joint_cost p w hp hx (hn hx x.1.2 x.2)
  intro i a _ _
  rw [show r = amounts c p b from rfl,amount_eq]
  exact compensated (aggregate g'.good ((Bool.and_eq_true ..).mp v).1 i (a*Pole.flat p i))
    hm ht (hp i) (hc i) g'.site

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

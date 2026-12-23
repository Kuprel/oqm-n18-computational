import N18.Radial.ChartTinyExchange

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

theorem Survey.exchange (g : Survey S A d vs) (hw : ∀ i, 0 < Pole.flat w i)
    (hd : ∀ {R : Frame}, Interior R → ∀ s b, 0 ≤ d (tag s b R)) :
    Survey S A (rescale w d) (changeScale w vs) := by
  constructor
  · intro b hb E hE
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hE
    exact (g.good u hu e he).exchange hw hd
  filter_upwards [g.site] with x hx
  obtain ⟨u,hu,e,he,hi⟩ := hx
  exact ⟨_,List.mem_map_of_mem (f := fun b : Batch => (b.1,b.2.map (Wing.exchange w))) hu,
    _,List.mem_map_of_mem (f := Wing.exchange w) he,hi⟩

theorem rescale_meas (w : Vector) (hd : Measurable d) : Measurable (rescale w d) :=
  hd.div (Finset.measurable_fun_sum _ fun i _ => (mark_meas i).mul measurable_const)

theorem rescale_int (hw : ∀ i, 0 < Pole.flat w i)
    (hd : Measurable d) (hi : Integrable d tableLaw) :
    Integrable (rescale w d) tableLaw := by
  have h := integrable_finsetSum (Finset.univ : Finset Axis)
    (fun i _ => share_int hw hd hi i)
  refine h.congr ?_
  filter_upwards [Mesh.almost] with x hx
  change (∑ i, mark i x * (d x / bill mark (Pole.flat w) x)) = _
  rw [← Finset.sum_mul,show (∑ i, mark i x) = 1 from Cap.mark_one x.1.2 x.2 hx,one_mul]
  rfl

def joint (p w : Vector) := cache (fun i => p i * w i)

theorem joint_cost (p w : Vector) (hp : ∀ i, 0 < Pole.flat p i)
    {x : Table} (hx : Interior x.1.1) (hn : 0 ≤ d x) :
    (∑ i, Pole.flat (joint p w) i * cost p (rescale w d) i x) ≤ d x := by
  have eq (i : Axis) : Cap.cost unit (rescale w d) i x = Cap.cost w d i x := by
    simp only [Cap.cost,share,show bill mark (Pole.flat unit) x = 1 from unit_cost x.1.2 x.2 hx,
      div_one,rescale]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (Cap.cost_sum w x hn)
  intro i _
  rw [cost,eq,show Pole.flat (joint p w) i = Pole.flat p i * Pole.flat w i by simp [Pole.flat,joint,cache_eq]]
  field_simp [(hp i).ne']

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

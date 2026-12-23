import N18.Radial.ChartTinyFocusLeg

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

theorem tag_meas (s b : Bool) :
    MeasurableSet {x : Table | x = tag s b x.1.1} := by
  have g : Measurable (fun x : Table => (x.1.2,x.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have e : {x : Table | x = tag s b x.1.1} =
      (fun x : Table => (x.1.2,x.2)) ⁻¹' {(s,b)} := by
    ext x
    rcases x with ⟨⟨R,u⟩,v⟩
    simp [tag]
  exact e.symm ▸ g (measurableSet_singleton _)

theorem e_meas (T : Tilt) : Measurable T.e := by
  have hm : Measurable orient := Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const
  exact (hm.comp T.rot.continuous_along.measurable).mul (hm.comp zed_cont.measurable)

theorem y_meas (T : Tilt) (B : Ring) : Measurable (B.y T) :=
  measurable_const.mul ((measurable_const.mul (rect_meas T.rot).fst).sub measurable_const)

theorem bill_meas (T : Tilt) (B : Ring) :
    Measurable fun R => B.y T R + T.offset B.C R B.b := by
  have hz : Measurable Hats.height := zed_cont.abs.measurable
  exact (y_meas T B).add (measurable_const.mul (measurable_const.mul
    (hz.sub (((e_meas T).mul measurable_const).mul measurable_const))))

theorem removed_meas (T : Tilt) : MeasurableSet (removed T) := by
  let A := fun B : Ring => {x : Table | x = tag B.C.straight B.b x.1.1 ∧
    B.y T x.1.1 ∈ Icc (0:ℝ) B.span ∧ B.y T x.1.1 + T.offset B.C x.1.1 B.b ≤ 0}
  have m (B : Ring) : MeasurableSet (A B) :=
    (tag_meas _ _).inter ((measurable_fst.comp measurable_fst)
      (((y_meas T B) measurableSet_Icc).inter (measurableSet_le (bill_meas T B) measurable_const)))
  have e : removed T = {x | ∃ B ∈ partners, x ∈ A B} := by
    ext x
    simp only [removed,partners,A,mem_ofPred_eq,List.mem_filter,decide_eq_true_eq,and_assoc]
  rw [e]
  generalize partners = ys
  induction ys with
  | nil => simp
  | cons B ys ih =>
    have h : {x | ∃ j ∈ B::ys, x ∈ A j} = A B ∪ {x | ∃ j ∈ ys, x ∈ A j} := by
      ext x; simp [or_and_right,exists_or]
    rw [h]
    exact (m B).union ih

theorem Leg.live_meas (L : Leg) (T : Tilt) : MeasurableSet (L.live T) :=
  (tag_meas _ _).inter ((measurable_fst.comp measurable_fst)
    (((y_meas T L.ring) measurableSet_Icc).inter
      (((e_meas T) (measurableSet_singleton _)).inter
        (measurableSet_lt measurable_const (bill_meas T L.ring)))))

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

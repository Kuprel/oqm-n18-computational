import N18.Radial.ChartTinyRidgeBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (factor bound)
open Cap (whole elevation)

def removed (r : ℝ) (T : Tilt) := {x | ∃ B ∈ Ring.all, x ∈ free r T B}

theorem removed_meas (r : ℝ) (T : Tilt) : MeasurableSet (removed r T) := by
  have g (l : List Ring) : MeasurableSet {x | ∃ B ∈ l, x ∈ free r T B} := by
    induction l with
    | nil => simp
    | cons B l ih =>
      have e : {x | ∃ j ∈ B::l, x ∈ free r T j} = free r T B ∪ {x | ∃ j ∈ l, x ∈ free r T j} := by
        ext x
        simp [or_and_right,exists_or]
      rw [e]
      refine MeasurableSet.union ?_ ih
      unfold free
      split
      · exact MeasurableSet.empty
      exact Sector.area_meas _ _ _ _
  exact g _

theorem removed_other {r : ℝ} {T : Tilt} {x : Table} (hx : x ∈ removed r T) : ¬primary x := by
  obtain ⟨B,_,h⟩ := hx
  unfold free at h
  split at h
  · contradiction
  exact (whole B).other T h (by assumption)

theorem removed_fee {r : ℝ} {K : Rates} (h : bound K) {T : Tilt} (hnr : Range T r) (i : Axis) :
    Major {x | x ∈ removed r T ∧ Interior x.1.1}
      (bill mark (K i)) (T.c * debitRate r i) := by
  have g := Major.list (A := {x | x ∈ removed r T ∧ Interior x.1.1})
    (S := fun B => {x | x ∈ free r T B ∧ Interior x.1.1})
    (c := fun B => T.c * r * elevation i * fee B) Ring.all
    (fun B _ => direct_major h hnr B i)
    (by rintro x ⟨⟨B,hB,hx⟩,hi⟩; exact ⟨B,hB,hx,hi⟩)
  refine g.widen (le_of_eq ?_)
  simp only [Ring.all,Ring.parts,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,debitRate]
  norm_num [fee,Wing.factor,Circle.straight]
  ring

theorem precharge {r : ℝ} {K : Rates} {Q : Scenario} {A : Set Table}
    (ha : Obstruction K Q.f A) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : bound K) (hnr : Range Q.T r) :
    Obstruction K (Q.residual (debitRate r)) (A \ removed r Q.T) := by
  have HB := ha.meas.diff (removed_meas r Q.T)
  have sub : A \ removed r Q.T ⊆ A := Set.sdiff_subset
  have f : ∀ x ∈ A \ (A \ removed r Q.T), x ∈ removed r Q.T := by
    intro x hx
    exact by_contra (fun e => hx.2 ⟨hx.1,e⟩)
  have hh (i j : Axis) (hi : partner i) (hj : partner j) : K i j = 0 :=
    le_antisymm ((h i j hj).trans_eq (by rw [elevation,if_neg (not_lt.mpr hi),mul_zero])) (hk i j)
  have e : Q.residual (debitRate r) = fun x => Q.f x - bill mark (fun i => Q.T.c*debitRate r i) x := by
    funext x
    rw [Scenario.residual,debit,bill_scale]
  rw [e]
  refine ha.precharge hs Q.integ HB sub (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hh (masses_secondary (ha.meas.diff HB) fun x hx => removed_other (f x hx))
  intro i
  have g : ∀ᵐ x ∂tableLaw.restrict (A \ (A \ removed r Q.T)), x ∈ removed r Q.T ∧ Interior x.1.1 := by
    filter_upwards [ae_restrict_mem (ha.meas.diff HB),ae_restrict_of_ae Mesh.almost] with x hx hi
    exact ⟨f x hx,hi⟩
  have u := (removed_fee h hnr i).integral (bill_int mark_int _).integrableOn g
  rw [bill_integral mark_int] at u
  exact u

def strip (r : ℝ) (T : Tilt) (B : Ring) : Strip :=
  ⟨T.rot,T.k,(B.C.root:ℝ) + sign B.pos * shift r T B,sign B.pos,0,1,
    T.k_pos,by cases B.pos <;> simp [sign],zero_le_one⟩

theorem strip_eq (r : ℝ) (T : Tilt) (B : Ring) (R : Frame) :
    (strip r T B).y R = B.y T R - shift r T B := by
  simp only [Strip.y,strip,Ring.y,Tilt.xi]
  linear_combination -shift r T B * sign_sq B.pos

theorem remains {r : ℝ} (hr : 0 ≤ r) {T : Tilt} {x : Table} (hx : x ∉ removed r T) :
    ∃ B ∈ Ring.all, x = tag B.C.straight B.b x.1.1 ∧
      (strip r T B).y x.1.1 ∈ Icc 0 (B.span:ℝ) := by
  obtain ⟨B,hB,he,hy⟩ := Ring.cover T x
  refine ⟨B,hB,he,?_⟩
  rw [strip_eq]
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (shift_nn hr T B)).trans hy.2⟩
  unfold shift
  split
  · exact hy.1
  next h =>
    by_contra! h'
    apply hx
    refine ⟨B,hB,?_⟩
    rw [free,if_neg h]
    have e := congrArg (fun a : Table => (a.1.2,a.2)) he
    exact ⟨e,⟨hy.1,h'.le⟩,(rect_range T.rot x.1.1).2⟩


end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

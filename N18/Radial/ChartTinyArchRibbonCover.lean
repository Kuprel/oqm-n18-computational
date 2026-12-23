import N18.Radial.ChartTinyArchRibbonIndex

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Ribbon
open Floe Arch.Directed
set_option maxHeartbeats 700000

def settle (fan : Fan) (g a : Base) (P : Route) :=
  finePanels Native.table g a ((corridors P).flatMap (tiles fan))

variable {fan : Fan}

theorem payAll {g a : Base} {T : Tilt} {U : Cells} {K : Bank.Rates} {P : Route}
    (h : Setup a T) {v : ℚ} (d : Dilation a T v) (hu : ∀ i j, K i j ≤ U i j) (ok : usable P = true) (i : Axis) :
    Major (regular (rejected fan T g v P)) (billAt K i)
      ((v:ℝ)*(Arch.Directed.cost U i (settle fan g a P) : ℝ)) := by
  rw [settle,tiles_eq]
  exact refineMerged h d hu (fun _ hy => ⟨(panel_ok ok hy).1,(panel_ok ok hy).2.1⟩) i


theorem pay {Q : Scenario} {g a : Base} {U : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup a Q.T) {q : ℚ} (d : Dilation a Q.T q) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hb : Cap.bound L) (ha : MeasurableSet A) (ht : ∀ x ∈ A, x ∈ rejected fan Q.T g q P)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ regular (rejected fan Q.T g q P))
    (i : Axis) :
    Tiny.quote K (masses A) i ≤ person (boost q (Shade.prepared U (settle fan g a P))) i := by
  rw [boost_eq,ShadePay.person_eq]
  split
  · rw [← billAt_integral]
    exact (payAll h d hu ok i).integral (billAt_integrable K i).integrableOn sub
  next hi =>
    rw [mul_zero]
    have e : Cap.elevation i = 0 := by
      rw [Cap.elevation]
      split
      · have z : i.1 = 0 := Fin.ext (by omega)
        rw [z]
        norm_num [catalogue]
      rfl
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : partner j
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ (masses_nn A j)
      exact ((hk i j).trans (hb i j hj)).trans_eq (by rw [e,mul_zero])
    rw [masses_secondary ha (fun x hx => omit_partner (ht x hx)) j hj,mul_zero]



def unit (fan : Fan) (U : Cells) (g a : Base) (P : Route) :=
  Shade.prepared U (settle fan g a P)

theorem deduct {p : Arch.Directed.Pair} {Q : Scenario} {g a : Base} {U : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup a Q.T) {q : ℚ} (d : Dilation a Q.T q) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hb : Cap.bound L) (hs' : ∀ i j, K i j = K j i)
    (hn' : ∀ i j, 0 ≤ K i j) (hh : ∀ i, person (unit fan U g a P) i ≤ person p i) (ha : Obstruction K Q.f A) :
    Obstruction K (net Q (boost q p)) (A \ rejected fan Q.T g q P) := by
  let D := rejected fan Q.T g q P
  have mh := ha.meas.diff (omit_meas fan Q.T g q P)
  have hD (x : Table) (hx : x ∈ A \ (A \ D)) : x ∈ D :=
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have hzero (i j : Axis) (hi : partner i) (hj : partner j) : K i j = 0 :=
    le_antisymm (((hk i j).trans (hb i j hj)).trans_eq
      (by rw [Cap.elevation,if_neg (not_lt.mpr hi),mul_zero])) (hn' i j)
  refine ha.precharge hs' Q.integ mh Set.sdiff_subset (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hzero (masses_secondary (ha.meas.diff mh)
      (fun x hx => omit_partner (hD x hx)))
  intro i
  refine (pay (Q := Q) h d ok hu hk hb (ha.meas.diff mh) hD (by
    filter_upwards [ae_restrict_mem (ha.meas.diff mh),ae_restrict_of_ae Mesh.almost]
      with x hx hi
    exact ⟨hD _ hx,hi⟩) i).trans ?_
  rw [boost_eq,boost_eq]
  exact mul_le_mul_of_nonneg_left (hh i) (Rat.cast_nonneg.mpr d.pos.le)


end Ribbon

namespace Ribbon
open Floe Arch.Directed Arch.Skewed
set_option maxHeartbeats 700000

variable {fan : Fan} {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {p p' : Arch.Directed.Pair} {q : ℚ} {P : Route}
    {A : Set Table}

theorem activeFull (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true)
    (hp : p.check = true)
    (hv : checkBlocks (((corridors P).flatMap (tiles fan)).flatMap (Floe.retainAt Native.table r g p)) = true) :
    Cover (Arch.Directed.net Q p') (regular (alive fan Q.T g q P))
      (((corridors P).flatMap (tiles fan)).flatMap (Floe.retainAt Native.table r g p)) := by
  rw [tiles_eq,List.flatMap_map] at hv ⊢
  refine merge_cover (F := fun y => Floe.active Q.T g q y.b y.l y.u) ?_
  intro y hy
  obtain ⟨hb,hl,hu⟩ := panel_ok ok hy
  exact Floe.active_cover (y := y) h d hd k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))

theorem cover (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true)
    (hp : p.check = true)
    (hv : checkBlocks (((corridors P).flatMap (tiles fan)).flatMap (Floe.retainAt Native.table r g p)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ rejected fan Q.T g q P) :
    Covered (Arch.Directed.net Q p') A
      (((corridors P).flatMap (tiles fan)).flatMap (Floe.retainAt Native.table r g p)) := by
  refine ⟨_,activeFull h d hd k ok hp hv,?_⟩
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (full fan Q.T d.one ok),ae_restrict_of_ae Mesh.almost] with x hx hp hR
  obtain ⟨y,hy,hx'⟩ := hp
  exact ⟨⟨y,hy,Floe.split_point (Q := Q) (y := y) hx' (fun h => sub x hx ⟨y,hy,h⟩)⟩,hR⟩

theorem shelter {s : ℚ} {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {p p' : Arch.Directed.Pair} {q : ℚ} {P : Route} {A : Set Table} {v : Values}
    (h : Setup g Q.T) (d : Dilation g Q.T q) (hd : Account q p p') (k : Prepared r Q) (ok : usable P = true) (hp : p.check = true)
    (hv : checkBlocks (((corridors P).flatMap (tiles fan)).flatMap (Floe.retainAt Native.table r g p)) = true) (hm : MeasurableSet A)
    (sub : ∀ x ∈ A, x ∉ rejected fan Q.T g q P)
    (hg : ((corridors P).flatMap (tiles fan)).all (Floe.guard s Native.table r g p v) = true)
    (ha : ∀ x ∈ A, net Q p' x ≤ bill mark (vector v) x) :
    ∀ᵐ x ∂tableLaw.restrict A, sheltered s x := by
  rw [tiles_eq,List.flatMap_map] at hv
  rw [tiles_eq] at hg
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae (full fan Q.T d.one ok),ae_restrict_of_ae Mesh.almost] with x hx hP hR
  obtain ⟨y,hy,hx'⟩ := hP
  obtain ⟨hb,hl,hu⟩ := panel_ok ok hy
  have test := List.all_eq_true.mp hg (parcel y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
  rw [Floe.guard,Bool.or_eq_true] at test
  rcases test with lt|eq
  · exact Floe.fixed_sign (y := y) h d hb hl hu hx' hR lt
  have g' := Floe.active_cover (y := y) h d hd k hb hp hl hu (fun b hm =>
    by unfold Ordered; exact of_decide_eq_true (List.all_eq_true.mp hv b (List.mem_flatMap.mpr ⟨y,hy,hm⟩)))
  have a := Floe.split_point (Q := Q) (g := g) (q := q) (y := y) hx' (fun h => sub x hx ⟨y,hy,h⟩)
  have gt := g'.trimmed v
  have e : sift (Floe.retainAt Native.table r g p (parcel y)) v = [] :=
    List.isEmpty_iff.mp eq
  rw [e] at gt
  cases gt with
  | nil h => exact (h ⟨⟨a,hR⟩,ha x hx⟩).elim

end Ribbon

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

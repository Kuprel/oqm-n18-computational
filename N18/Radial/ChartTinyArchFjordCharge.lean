import N18.Radial.ChartTinyArchFjordMajor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed

def amplify (q : ℚ) (v : Values) : Values := create (fun i => q*TinyNative.Delta.entry v i)

def boost (q : ℚ) (p : Arch.Directed.Pair) : Arch.Directed.Pair := ⟨amplify q p.pos,amplify q p.neg⟩

theorem amplify_eq (q : ℚ) (v : Values) (i : Axis) :
    vector (amplify q v) i = (q:ℝ)*vector v i := by
  simp only [amplify,vector,entry_create,entry_face,Rat.cast_mul]

theorem boost_eq (q : ℚ) (p : Arch.Directed.Pair) (i : Axis) :
    person (boost q p) i = (q:ℝ)*person p i := by
  simp only [person,boost,amplify_eq]
  split <;> rfl

theorem glowPay {Q : Scenario} {g : Base} {U : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup g Q.T) {q : ℚ} (d : Dilation g Q.T q) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hb : Cap.bound L) (ha : MeasurableSet A) (ht : ∀ x ∈ A, x ∈ Floe.omitted Q.T g q P)
    (sub : ∀ᵐ x ∂tableLaw.restrict A, x ∈ regular (Floe.omitted Q.T g q P))
    (i : Axis) :
    Tiny.quote K (masses A) i ≤ person (boost q (Shade.prepared U (lossesAll g P))) i := by
  rw [boost_eq,ShadePay.person_eq]
  split
  · rw [← billAt_integral]
    exact (glowLoss h d hu ok i).integral (billAt_integrable K i).integrableOn sub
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
    rw [masses_secondary ha (fun x hx => Floe.omitted_partner (ht x hx)) j hj,mul_zero]



def initialPay (U : Cells) (g : Base) (P : Route) :=
  Shade.prepared U (lossesAll g P)

theorem deduct {Q : Scenario} {g : Base} {U : Cells} {K L : Bank.Rates}
    {P : Route} {A : Set Table}
    (h : Setup g Q.T) {q : ℚ} (d : Dilation g Q.T q) (ok : usable P = true)
    (hu : ∀ i j, K i j ≤ U i j) (hk : ∀ i j, K i j ≤ L i j)
    (hb : Cap.bound L) (hs' : ∀ i j, K i j = K j i)
    (hn' : ∀ i j, 0 ≤ K i j) (ha : Obstruction K Q.f A) :
    Obstruction K (net Q (boost q (initialPay U g P))) (A \ Floe.omitted Q.T g q P) := by
  let D := Floe.omitted Q.T g q P
  have mh := ha.meas.diff (Floe.omitted_meas Q.T g q P)
  have hD (x : Table) (hx : x ∈ A \ (A \ D)) : x ∈ D :=
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have hh (i j : Axis) (hi : partner i) (hj : partner j) : K i j = 0 :=
    le_antisymm (((hk i j).trans (hb i j hj)).trans_eq
      (by rw [Cap.elevation,if_neg (not_lt.mpr hi),mul_zero])) (hn' i j)
  refine ha.precharge hs' Q.integ mh Set.sdiff_subset (integral_nonneg Q.nonneg) ?_ ?_
  · exact partner_energy hh (masses_secondary (ha.meas.diff mh)
      (fun x hx => Floe.omitted_partner (hD x hx)))
  exact glowPay (Q := Q) h d ok hu hk hb (ha.meas.diff mh) hD (by
    filter_upwards [ae_restrict_mem (ha.meas.diff mh),ae_restrict_of_ae Mesh.almost]
      with x hx hi
    exact ⟨hD _ hx,hi⟩)

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

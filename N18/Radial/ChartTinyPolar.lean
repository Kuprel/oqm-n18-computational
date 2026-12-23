import N18.Radial.ChartTinyChain

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

theorem irrational_height :
    ∀ᵐ x ∂tableLaw, ∀ q : ℚ, Hats.height x.1.1 ≠ q := by
  apply table_ae
  intro s b
  rw [ae_all_iff]
  intro q
  have hz : uniform (Hats.height ⁻¹' {(q:ℝ)}) = 0 := by
    rw [← Measure.map_apply Hats.height_cont.measurable (measurableSet_singleton _)]
    change uniform.map (fun R => |zed R|) {(q:ℝ)} = 0
    rw [absolute_law]
    exact measure_singleton _
  refine ae_iff.mpr (measure_mono_null ?_ hz)
  intro R hR
  exact not_not.mp hR

variable {S : Source} {step : ℚ} {d : Table → ℝ} {zs : List Zone}

theorem complete_ok (h : Endpoint S step d) (hc : complete zs = true) (A : Set Table) :
    Covers A d (series S.data step zs) := by
  obtain ⟨hv,hs⟩ := (Bool.and_eq_true ..).mp hc
  constructor
  · intro e he
    obtain ⟨Z,hz,rfl⟩ := List.mem_map.mp he
    exact Z.good h (List.all_eq_true.mp hv Z hz)
  filter_upwards [ae_restrict_of_ae Mesh.almost,ae_restrict_of_ae irrational_height] with x hx hq
  rcases x with ⟨⟨R,s⟩,b⟩
  have inList (u : Bool) : u ∈ [true,false] := by cases u <;> simp
  have chain := List.all_eq_true.mp (List.all_eq_true.mp hs s (inList s)) b (inList b)
  obtain ⟨Z,hz,hR⟩ := continuousChain_ok chain (z := Hats.height R)
    (by simpa using hx.height) hq
  obtain ⟨hm,hz'⟩ := List.mem_filter.mp hz
  have he : (s,b) = (Z.C.straight,Z.b) := of_decide_eq_true hz'
  refine ⟨Z.edge step (store S.data),List.mem_map_of_mem (f := fun Z : Zone =>
    Z.edge step (store S.data)) hm,R,?_,hx,hR⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rfl

structure Run where
  rounds : ℕ
  prices : Vector
  zones : List Zone

def certify (D : Ball.Data) (step : ℚ) (U : Cells) (L : Run) :=
  complete L.zones && test U L.rounds L.prices (series D step L.zones)

theorem certify_ok {L : Run} {U : Cells} {ps : List Patch} {r : ℝ} {E : Set Frame}
    (h : Endpoint S step d) (v : certify S.data step U L = true)
    (fits : Fits U (Bank.both r ps)) (hr : r ∈ Icc (0:ℝ) 1)
    (hm : ps.all matchPair = true) (hp : ps.all Patch.check = true)
    (hd : Measurable d) (hi : Integrable d tableLaw) (he : Shape E) :
    meets r ps d E := by
  obtain ⟨hc,ht⟩ := (Bool.and_eq_true ..).mp v
  have hs (i j : Axis) : Bank.both r ps i j = Bank.both r ps j i := add_comm _ _
  refine by_trim hm hr hp hs (fun _ _ => le_rfl) hd hi (fun A ha => ?_) he
  exact test_ok fits ht ha (complete_ok h hc A) (Bank.both_nn hr hp) hs hd hi h.nn

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

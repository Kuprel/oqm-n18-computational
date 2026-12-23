import N18.Radial.ChartRimMap
import N18.Radial.ChartTinyClosure

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Cap Pole

open Pole

def chain (u : ℚ) : ℚ → List Cell → Bool
  | a,[] => decide (a = u)
  | a,J::js => decide (a = J.l) && chain u J.u js

theorem chain_ok {u a : ℚ} {js : List Cell} {x : ℝ}
    (h : chain u a js = true) (hx : x ∈ Icc (a:ℝ) u) (hne : ∀ q : ℚ, x ≠ q) :
    ∃ J ∈ js, x ∈ Ioo (J.l:ℝ) J.u := by
  induction js generalizing a with
  | nil =>
    have he : a = u := of_decide_eq_true h
    rw [he] at hx
    exact (hne u (le_antisymm hx.2 hx.1)).elim
  | cons J js ih =>
    obtain ⟨e,h⟩ := (Bool.and_eq_true ..).mp h
    rcases lt_or_gt_of_ne (hne J.u) with he|he
    · rw [of_decide_eq_true e] at hx
      exact ⟨J,List.mem_cons_self ..,lt_of_le_of_ne hx.1 (Ne.symm (hne J.l)),he⟩
    obtain ⟨w,hw,hw'⟩ := ih h ⟨he.le,hx.2⟩
    exact ⟨w,List.mem_cons_of_mem _ hw,hw'⟩

theorem irrational (T : Tilt) (B : Ring) :
    ∀ᵐ x ∂tableLaw, ∀ q : ℚ, (strip T B).y x.1.1 ≠ q := by
  apply table_ae
  intro s b
  rw [ae_all_iff]
  intro q
  have hm := (strip T B).mass (le_refl (q:ℝ))
  rw [sub_self,mul_zero] at hm
  have hu := hm.antisymm measureReal_nonneg
  rw [measureReal_eq_zero_iff] at hu
  refine ae_iff.mpr (measure_mono_null ?_ hu)
  intro R hR
  have he : (strip T B).y R = q := not_not.mp hR
  exact ⟨⟨he.ge,he.le⟩,(rect_range T.rot R).2⟩

theorem generic (T : Tilt) :
    ∀ᵐ x ∂tableLaw, ∀ B ∈ Ring.all, ∀ q : ℚ, (strip T B).y x.1.1 ≠ q := by
  have h (bs : List Ring) :
      ∀ᵐ x ∂tableLaw, ∀ B ∈ bs, ∀ q : ℚ, (strip T B).y x.1.1 ≠ q := by
    induction bs with
    | nil => simp
    | cons B bs ih =>
      filter_upwards [irrational T B,ih] with x hx hx'
      exact List.forall_mem_cons.mpr ⟨hx,hx'⟩
  exact h _

abbrev Grid := Ring → List Cell

def full (Γ : Grid) := Ring.all.all fun B =>
  (Γ B).all (fun J => decide (0 ≤ J.l ∧ J.l < J.u)) && chain B.span 0 (Γ B)

def batches (G : Guide) (D : Ball.Data) (Γ : Grid) : List Batch :=
  let P := store Records.polar
  let A := store D
  Ring.all.map fun B => (B,(Γ B).map (fun J => J.edge B G (P B.C) (A B.C)))

theorem survey {Q : Scenario} {G : Guide} {Γ : Grid}
    (h : G.Valid Q) (hs : strong Q) (hv : full Γ = true) {A : Set Table}
    (ha : MeasurableSet A) :
    Survey (strip Q.T) (A \ removed Q.T) (Q.residual debitRate) (batches G Q.P.data Γ) := by
  have hf (B : Ring) (hB : B ∈ Ring.all) :=
    (Bool.and_eq_true ..).mp (List.all_eq_true.mp hv B hB)
  constructor
  · rintro b hb e he
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,c⟩ := of_decide_eq_true (List.all_eq_true.mp (hf _ hB).1 _ hJ)
    simpa only [store_eq] using J.good B h hs a c
  filter_upwards [ae_restrict_of_ae Mesh.almost,ae_restrict_of_ae (generic Q.T),
    ae_restrict_mem (ha.diff (removed_meas Q.T))] with x hx hn hx'
  obtain ⟨B,hB,he,hy⟩ := remains hx'.2
  obtain ⟨J,hJ,hj⟩ := chain_ok (hf _ hB).2 (x := (strip Q.T B).y x.1.1) (by simpa using hy)
    (hn B hB)
  let f := fun B : Ring => (B,(Γ B).map fun J =>
    J.edge B G (store Records.polar B.C) (store Q.P.data B.C))
  exact ⟨f B,List.mem_map_of_mem (f := f) hB,_,List.mem_map_of_mem
    (f := fun J : Cell => J.edge B G (store Records.polar B.C) (store Q.P.data B.C)) hJ,
    x.1.1,he,hx,hj⟩

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball

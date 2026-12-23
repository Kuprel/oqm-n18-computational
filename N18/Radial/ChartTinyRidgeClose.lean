import N18.Radial.ChartTinyRidgeBlock

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (Cell Grid full Batch chain_ok Survey strong testShared sweep capacity cap_ok bound)
theorem irrational (r : ℝ) (T : Tilt) (B : Ring) :
    ∀ᵐ x ∂tableLaw, ∀ q : ℚ, (strip r T B).y x.1.1 ≠ q := by
  apply table_ae
  intro s b
  rw [ae_all_iff]
  intro q
  have hm := (strip r T B).mass (le_refl (q:ℝ))
  rw [sub_self,mul_zero] at hm
  have hu := hm.antisymm measureReal_nonneg
  rw [measureReal_eq_zero_iff] at hu
  refine ae_iff.mpr (measure_mono_null ?_ hu)
  intro R hR
  have he : (strip r T B).y R = q := not_not.mp hR
  exact ⟨⟨he.ge,he.le⟩,(rect_range T.rot R).2⟩

theorem generic (r : ℝ) (T : Tilt) :
    ∀ᵐ x ∂tableLaw, ∀ B ∈ Ring.all, ∀ q : ℚ, (strip r T B).y x.1.1 ≠ q := by
  have h (bs : List Ring) :
      ∀ᵐ x ∂tableLaw, ∀ B ∈ bs, ∀ q : ℚ, (strip r T B).y x.1.1 ≠ q := by
    induction bs with
    | nil => simp
    | cons B bs ih =>
      filter_upwards [irrational r T B,ih] with x hx hx'
      exact List.forall_mem_cons.mpr ⟨hx,hx'⟩
  exact h _

def batches (G : Guide) (D : Ball.Data) (Γ : Grid) : List Batch :=
  let P := store Records.polar
  let A := store D
  Ring.all.map fun B => (B,(Γ B).map (fun J => block J B G (P B.C) (A B.C)))

theorem survey {Q : Scenario} {G : Guide} {Γ : Grid}
    (h : G.Valid Q) (hs : strong Q) (hv : full Γ = true) {A : Set Table}
    (ha : MeasurableSet A) :
    Survey (strip G.r Q.T) (A \ removed G.r Q.T) (Q.residual (debitRate G.r)) (batches G Q.P.data Γ) := by
  have hf (B : Ring) (hB : B ∈ Ring.all) :=
    (Bool.and_eq_true ..).mp (List.all_eq_true.mp hv B hB)
  constructor
  · rintro b hb e he
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,c⟩ := of_decide_eq_true (List.all_eq_true.mp (hf _ hB).1 _ hJ)
    simpa only [store_eq] using good J B h hs a c
  filter_upwards [ae_restrict_of_ae Mesh.almost,ae_restrict_of_ae (generic G.r Q.T),
    ae_restrict_mem (ha.diff (removed_meas G.r Q.T))] with x hx hn hx'
  obtain ⟨B,hB,he,hy⟩ := remains h.1.1.1 hx'.2
  obtain ⟨J,hJ,hj⟩ := chain_ok (hf _ hB).2 (x := (strip G.r Q.T B).y x.1.1) (by simpa using hy)
    (hn B hB)
  let f := fun B : Ring => (B,(Γ B).map fun J =>
    block J B G (store Records.polar B.C) (store Q.P.data B.C))
  exact ⟨f B,List.mem_map_of_mem (f := f) hB,_,List.mem_map_of_mem
    (f := fun J : Cell => block J B G (store Records.polar B.C) (store Q.P.data B.C)) hJ,
    x.1.1,he,hx,hj⟩

structure Job where
  G : Guide
  Γ : Grid
  n : ℕ
  p : Vector
  w : Vector

def validate (D : Ball.Data) (U : Cells) (J : Job) :=
  full J.Γ && testShared U J.p J.w capacity (sweep U capacity J.n (batches J.G D J.Γ))

theorem close {Q : Scenario} {J : Job} {U : Cells} {K : Rates}
    (hv : validate Q.P.data U J = true)
    (h : J.G.Valid Q) (h₀ : strong Q) (hm : Measurable Q.f)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hu : Cap.symm K) (hb : bound K) (hf : Fits U K) {A : Set Table}
    (ha : Obstruction K Q.f A) : False := by
  obtain ⟨hc,ht⟩ := (Bool.and_eq_true ..).mp hv
  have g := survey h h₀ hc ha.meas
  have o := precharge ha hk hs hb h.1
  exact (g.sweep_ok o hu hf (cap_ok o) J.n).shared ht o hu hk hs hf (debit_meas hm _ _)
    (Q.residual_int _) (nonneg h h₀) (cap_ok o)


end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

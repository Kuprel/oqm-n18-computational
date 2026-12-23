import N18.Radial.ChartNorthVerify
import N18.Radial.ChartSwitch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First


variable {r : ℝ} {ps : List Offers.Patch} {E : Set Frame}

structure Ticket (ps : List Offers.Patch) (r : ℝ) (F : Field) : Prop where
  checked : ∃ (s n depth : ℕ) (a : Fin 13 → ℝ) (H : Fast.Cache 13 Fast.Word)
    (X : Base.Data (design s)) (V : Fast.Sheet (n+1)) (A : Fixed.ArrayK),
    0 < s ∧ Pay.Matrix A r ps ∧ Base.Lower (design s) (Base.read (design s) X) F ∧
    Ground (design s) a F ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, (H.get i).interval.Holds (a i)) ∧
    verify X H V A depth = true

theorem Ticket.apply {F : Field} {d : Table → ℝ} (v : Ticket ps r F)
    (M : Model ps r d F) (hE : Shape E) : Offers.meets r ps d E := by
  obtain ⟨s,n,depth,a,H,X,V,A,hs,h,hl,hg,ha,he,hv⟩ := v.checked
  have hi := M.int.congr M.exactness.ae
  have hu := (integral_congr_ae M.exactness.ae).symm.trans M.unit
  intro W hw e
  apply (M.deficit_le hw).mp
  apply verify_ok hs h M.rate M.checks hi hu hl hg ha he hv hw
  rw [e]
  norm_num [rad]
  exact ⟨(NorthSize.range _).1,hE.2.1⟩

theorem outer_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)
    (v : Ticket Offers.outerPairs (bias p/(7/100)) (surface wide (7/100) (bias p) t))
    (hE : Shape E) : Bridge.paid hp hq ht E :=
  Bridge.paid_of_meets hE.1 (v.apply (outer_model hp hq ht) hE)

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball

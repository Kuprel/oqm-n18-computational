import N18.Radial.ChartMidRun

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chord

def OuterRows :=
  Run true false 1500 9000 60000 5100 (0::fineLow) ∧
  Run true true 1500 9000 60000 6500 (990000::fineHigh) ∧
  Run true false 1500 9000 70000 5100 (0::fineLow) ∧
  Run true true 1500 9000 70000 6500 (990000::fineHigh)

theorem OuterRows.valid (h : OuterRows) : Curvature.OuterNodes := by
  obtain ⟨a,b,c,d⟩ := h
  intro E hE he k hk
  have hm : NorthSize.q (northTag ⁻¹' E) ∈ Icc (massAt 1500) (massAt 9000) := by
    norm_num [massAt]
    exact he
  have p : Mesh.rad 60000 = 3/50 := by norm_num [Mesh.rad]
  have q : Mesh.rad 70000 = 7/100 := by norm_num [Mesh.rad]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  change Nodes (reading true false E k) (1/5100) (0::fineLow) ∧
    Nodes (reading true true E k) (1/6500) (990000::fineHigh)
  rcases hk with rfl|rfl
  · exact ⟨by simpa only [Nat.cast_ofNat] using a.nodes hE hm p,
           by simpa only [Nat.cast_ofNat] using b.nodes hE hm p⟩
  · exact ⟨by simpa only [Nat.cast_ofNat] using c.nodes hE hm q,
           by simpa only [Nat.cast_ofNat] using d.nodes hE hm q⟩

theorem at_zero : Mesh.rad 0 = 0 := by norm_num [Mesh.rad]
theorem at_one : Mesh.rad 15000 = 3/200 := by norm_num [Mesh.rad]
theorem at_two : Mesh.rad 30000 = 3/100 := by norm_num [Mesh.rad]
theorem at_three : Mesh.rad 45000 = 9/200 := by norm_num [Mesh.rad]
theorem at_four : Mesh.rad 60000 = 3/50 := by norm_num [Mesh.rad]

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

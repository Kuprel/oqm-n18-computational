import N18.Radial.ChartSpacing

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Real Mesh Bank N18.Interpolation.LabelLaw.Ball.Offers

def list := (List.finRange 22).map fun i => (catalogue i).node

theorem support {ps : List Patch} (h : ps.all matchPair = true) : Grid.support list ps := by
  intro q hq
  have k := indices (List.all_eq_true.mp h q hq)
  exact ⟨List.mem_map.mpr ⟨index (left q),by simp,by rw [k.1]; rfl⟩,
    List.mem_map.mpr ⟨index (right q),by simp,by rw [k.2]; rfl⟩⟩

def rising (i : Fin 13) (q : Node) :=
  decide (q.l < q.m ∧ q.l ≤ z i.val ∧ z (i.val+1) ≤ q.m)

def falling (i : Fin 13) (q : Node) :=
  decide (q.m < q.r ∧ q.m ≤ z i.val ∧ z (i.val+1) ≤ q.r)

def absent (i : Fin 13) (q : Node) :=
  decide ((z (i.val+1) ≤ q.l ∧ q.l < q.m) ∨ (q.r ≤ z i.val ∧ q.m < q.r))

def known (i : Fin 13) (q : Node) := rising i q || falling i q || absent i q

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem all_known : ∀ (i : Fin 13) (j : Fin 22),
    known i (catalogue j).node = true := by decide +kernel

theorem known_of_mem (i : Fin 13) {q : Node} (h : q ∈ list) : known i q = true := by
  obtain ⟨j,_,hj⟩ := List.mem_map.mp h
  rw [← hj]
  exact all_known i j

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball

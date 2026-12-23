import N18.Radial.ChartTinyArchCollect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


/-- All active sites, up to the null set of chart boundaries. -/
def Covered (d : Table → ℝ) (A : Set Table) (bs : List Block) :=
  ∃ D, Cover d D bs ∧ ∀ᵐ x ∂tableLaw.restrict A, x ∈ D

def Budget (A : Set Table) (c : Values) := ∀ i, Cap.twin (masses A) i ≤ vector c i

namespace Covered
variable {d : Table → ℝ} {A : Set Table} {K : Rates} {U : Cells}
    {bs : List Block} {w p c : Values}

theorem totals (h : Covered d A bs) : Budget A (TinyNative.Delta.totals bs) := by
  obtain ⟨_,h,e⟩ := h
  intro i
  rw [← Cap.mid_total]
  exact (h.masses i).integral (Cap.mid_int i).integrableOn e

theorem update (h : Covered d A bs) (hc : Budget A c) :
    Budget A (TinyNative.Delta.update c bs) := by
  intro i
  rw [TinyNative.Delta.update,vector_create,entry_face,entry_face,Rat.cast_min]
  exact le_min (hc i) (h.totals i)

theorem trim (h : Covered d A bs) (ha : Obstruction K d A)
    (v : ∀ i, quote K (masses A) i ≤ vector p i) : Covered d A (sift bs p) := by
  obtain ⟨D,h,z⟩ := h
  refine ⟨_,h.trimmed p,?_⟩
  filter_upwards [ae_restrict_mem ha.meas,z] with x hx hy
  exact ⟨hy,(ha.active x hx).trans (bill_mono v x)⟩

theorem final (g : Covered d A bs) (cert : TinyNative.Delta.complete U w p bs = true)
    (ha : Obstruction K d A) (hu : Cap.symm K) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (h : Fits U K) (hd : Measurable d)
    (hi : Integrable d tableLaw) : False := by
  obtain ⟨D,g,z⟩ := g
  let r := charges bs w
  let t := create fun i => TinyNative.Delta.entry p i * TinyNative.Delta.entry r i
  have hv (i : Axis) : 0 < vector w i ∧ 0 < vector p i ∧ 0 < vector r i ∧
      vector (contract U t) i ≤ vector p i * vector w i := by
    unfold TinyNative.Delta.complete at cert
    have a := of_decide_eq_true (every_ok cert i)
    simp only [entry_face] at a
    unfold vector
    exact_mod_cast a
  have ht : vector t = fun i => vector p i * vector r i := by
    funext i
    simp only [t,vector,entry_create,entry_face,Rat.cast_mul]
  have hw (i : Axis) := (hv i).1
  have hp (i : Axis) := (hv i).2.1
  have hr (i : Axis) := (hv i).2.2.1
  refine obstruction ha hu hk hs hw (symm w) hp hr ?_ hd hi z g.nonneg
    (fun i a => g.price hw i a (hr i))
  intro i
  rw [← ht,← quote_eq hu hs h t i]
  exact (hv i).2.2.2

end Covered

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

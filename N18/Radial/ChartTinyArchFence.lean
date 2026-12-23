import N18.Radial.ChartTinyDeltaSweep
import N18.Radial.ChartTinyArchGuard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

open TinyNative.Delta.Sweep
theorem inside_fence (cs : List Control) (g : Control) (hg : g ∈ cs) :
    (fence cs).a ≤ g.a ∧ g.b ≤ (fence cs).b := by
  cases cs with
  | nil => simp at hg
  | cons p cs =>
    rw [fence]
    change g ∈ p::cs at hg
    induction cs generalizing p g with
    | nil =>
      obtain rfl : g = p := by simpa using hg
      exact ⟨le_rfl,le_rfl⟩
    | cons c cs ih =>
      rw [List.foldl_cons]
      let x : Control := ⟨min p.a c.a,max p.b c.b⟩
      rcases List.mem_cons.mp hg with rfl|hg
      · obtain ⟨a,b⟩ := ih x x (by simp)
        exact ⟨a.trans (min_le_left ..),(le_max_left ..).trans b⟩
      rcases List.mem_cons.mp hg with rfl|hg
      · obtain ⟨a,b⟩ := ih x x (by simp)
        exact ⟨a.trans (min_le_right ..),(le_max_right ..).trans b⟩
      exact ih g x (List.mem_cons_of_mem _ hg)

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchSkip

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
theorem seed_floor (l h v : ℤ) (ps : List Cluster) (r : ℤ) :
    r ≤ Sweep.seed l h v ps r := by
  induction ps generalizing r with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [Sweep.seed]
    cases p.body with
    | nil => exact ih r
    | cons c cs => exact (le_max_left ..).trans (ih _)

theorem seed_roof (l h v : ℤ) (n : ℕ) (cs : List Control) (r d : ℤ) (hr : r ≤ d)
    (hy : ∀ g ∈ cs, Rank.bound l h g.a (g.b*v) ≤ d) :
    Sweep.seed l h v (groups n cs) r ≤ d := by
  induction n generalizing cs r with
  | zero => exact hr
  | succ n ih =>
    cases cs with
    | nil => exact hr
    | cons g gs =>
      rw [groups,Sweep.seed]
      apply ih
      · exact max_le hr (hy g (by simp))
      exact fun e he => hy e (List.mem_of_mem_drop he)

theorem amount_eq (l h v : ℤ) (cs : List Control) (r : ℤ) :
    Sweep.amount l h v (Sweep.prepare cs) r = Rank.maximum l h v cs r := by
  rw [Sweep.amount]
  split
  · next e =>
    obtain ⟨hr,hv,ord⟩ := e
    let a := Sweep.seed l h v (groups cs.length cs) r
    have ha : r ≤ a := seed_floor ..
    simp only [Sweep.prepare]
    rw [consume_groups hv ord cs.length cs a (hr.trans ha) le_rfl]
    have H := max_extend l h v a cs r hr
    rw [max_eq_left ha] at H
    rw [H]
    split
    · next b =>
      obtain ⟨d,hc⟩ := maximum_ok hr b le_rfl
      exact max_eq_right (seed_roof _ _ _ _ _ _ _ d (fun g hg => (hc g hg).2))
    have u := max_extend l h v 0 cs r hr
    rw [max_eq_right hr] at u
    split at u <;> omega
  rfl

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

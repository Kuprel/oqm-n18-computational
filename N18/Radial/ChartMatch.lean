import N18.Radial.ChartSelection

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


def Matches (p : Ball.Data) (P : Profile) := ∃ h : p.Signs, P.shape = p.model h

theorem matches_profile {p : Ball.Data} {m : ℕ} (ht : p.transforms = true)
    (hf : (p.checkSigns m && p.parity) = true) : Matches p (makeProfile ht hf) :=
  ⟨Ball.Data.signs ((Bool.and_eq_true _ _).mp hf).1,rfl⟩

theorem high_match : Matches Records.high Chart.high :=
  matches_profile Records.high_transforms Records.high_fields

theorem wide_match : Matches Records.outer Chart.wide :=
  matches_profile Records.outer_transforms Records.outer_fields

def source (u : Series.Cell) := if u.pole then Records.polar else Records.low

theorem source_ok (u : Series.Cell) : Matches (source u) u.starting := by
  unfold source Series.Cell.starting
  split
  · exact matches_profile Records.polar_transforms Records.polar_fields
  · exact matches_profile Records.low_transforms Records.low_fields

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

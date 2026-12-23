import N18.Radial.ChartMidRollingProof
import N18.Radial.ChartTinyArchCondensedRows
import N18.Radial.ChartTinyArchPairRows
import N18.Radial.ChartTinyDeltaHarbor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick
theorem harbor_pieces (x : Desk) (p : Values) (y : Parcel) :
    Harbor.pieces x p y = retain x.nodes x.rates x.frame p y.b y.l y.u := by
  unfold Harbor.pieces
  by_cases h : y.b.north = true
  · rw [if_pos h,retain,if_pos h]
    rfl
  rw [if_neg h]

theorem harbor_stock (x : Desk) (p : Values) (ts : List Parcel) :
    Harbor.stock x p ts = Quick.stockFor x p ts := by
  simp only [Harbor.stock,Quick.stockFor,harbor_pieces]

theorem harbor_paired (x : Desk) (L R : Cells) (a : Values) (j n : ℕ) (z : Values) :
    Harbor.paired x L R a j n z = Paired.check x L R a j n z := by
  simp only [Harbor.paired,Paired.check,harbor_stock,Rolling.retainedClips_eq]

theorem harbor_priced (x : Desk) (a : Values) (j n : ℕ) (z : Values) (b : ℚ) (ss : List Rank.Segment) :
    Harbor.priced x a j n z b ss = Cached.check x a j n z b ss := by
  simp only [Harbor.priced,Cached.check,harbor_stock,Rolling.retainedClips_eq,Shared.retainedClips_eq]
end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

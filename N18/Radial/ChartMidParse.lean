import N18.Radial.ChartMidHints
import N18.Radial.ChartMidKeyShelf

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)

namespace Whole

def parse (G : Layout) (k m : ℕ) (S : Hints.Source) (j : ℕ) : Part G k m :=
  let p := 88*(k+m)+178+j*(3+m*(k+1))
  ⟨Hints.word S.main p,Hints.word S.main (p+1),Hints.word S.main (p+2),
   Hints.matrix S.main (p+3) m (k+1),fun i a b s => Hints.bid S j G.cols i a.val b.val s⟩

def packet (G : Layout) (k m a b l r : ℕ) (dual lossless : Bool)
    (main caps : String) : Plan G k m :=
  let S := Hints.unpack main caps lossless G.rows G.cols
  ⟨Hints.factor S.main k m,dual,a,b,
   (List.range l).map (parse G k m S), (List.range r).map fun i => parse G k m S (l+i)⟩

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

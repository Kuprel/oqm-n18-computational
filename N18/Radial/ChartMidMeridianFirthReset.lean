import N18.Radial.ChartMidMeridianFirthHeight
import N18.Radial.ChartMidMeridianConiferRegion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Firth
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

def short (d : Plan) (v : ℚ) (ss : List Fence) : Plan := {d with u := v,ss := ss}

def primaryCells (g : Base) (r : TinyNative.Delta.Rates) (ss : List Fence) :=
  let D := (TinyNative.stash Native.table).val
  (Sail.cache D g (Sail.build D g r ss [])).main

theorem primary_eq (g : Base) (r : TinyNative.Delta.Rates) (ss : List Fence) :
    primaryCells g r ss = (panels ss).map (stamp g r) := by
  have he : Sail.build Native.table g r ss [] = Journal.build Native.table g r ss [] := by
    simp only [Sail.build_eq,← sky_eq,Travel.build,Sky.build,Travel.book_eq]
  simp only [primaryCells,Sail.cache_eq,Native.stash_eq,he,Balance.cache,
    Journal.build,panels,List.map_flatMap,List.map_map,Function.comp_def,Quick.arcRow]
  rfl

def revive (g : Base) (r : TinyNative.Delta.Rates) (ss : List Fence) (s : Tally.State) :
    Tally.State := {s with main := Locker.start (primaryCells g r ss)}

theorem restore {ws : List Lantern.Tariff} {s : Tally.State} {v : ℚ} {ss : List Fence}
    (ok : Forest.Good Q g r d K A ws s) (hs : reaches v 0 ss = true) :
    Forest.Good Q g r (short d v ss) K A ws (revive g r ss s) := by
  refine ⟨⟨Locker.valid_start _,ok.1.2⟩,ok.2.1,?_,ok.2.2.2⟩
  simp only [Tally.view,revive,Locker.cells_start,short,primary_eq]
  exact Main.init hs

end Grid.Joint.Firth
end LatitudeBand
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

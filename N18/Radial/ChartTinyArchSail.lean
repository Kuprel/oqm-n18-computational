import N18.Radial.ChartTinyArchFastRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Cruise
open Starter (pieces)
def hot : Values :=
  let a : Array ℤ := #[37813036412,22147222321,5813822346,160327817846,212720942879,261017070796,76750846205,107160744452,135015687928,168079437420,235600663727,301264070741,46058643320,41834438647,37509710865,268540096200,353302479472,431688503230,351014510076,376423791096,398572947173,216269144297,244107640291,271695985095,976816910083,988811584075,1000000000000,221863806204,166900481052,107662408432,92556387539,66719701612,39284726309,51620162314,37239205464,21988746381,42208034541,33767641093,24688411155,71300499700,71347750920,71248446431,46884664977,46768395834,46598953073,35731539762,35702275420,35650640653,2216605195,2216605195,2216605195,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000]
  create fun i => toQ (a[3*i.1.val+i.2.2.val]?.getD 1)

def reef (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces n h 0 (1/40) ++ pieces (n-1) h (1/40) (1/20) ++
      pieces (n-2) h (1/20) (1/10) ++ pieces 1 24 (1/10) (3/10) ++ pieces 0 40 (3/10) 1
    else pieces n h 0 (1/40) ++ pieces (n-1) h (1/40) (3/40) ++
      pieces 1 22 (3/40) (3/10) ++ pieces 0 30 (3/10) 1
  else
    pieces 4 5 0 (1/200) ++ pieces 2 6 (1/200) (3/100) ++
      pieces 0 24 (3/100) B.span


def sail (b : ℚ) (n h j k : ℕ) : RunRow := ⟨b,reef n h,j,k,hot⟩
def course (b : ℚ) (n h j k : ℕ) : RunRow := ⟨b,slim n h,j,k,hot⟩

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

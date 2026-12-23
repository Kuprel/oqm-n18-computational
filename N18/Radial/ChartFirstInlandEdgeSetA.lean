import N18.Radial.ChartTinyArchTippet
import N18.Radial.ChartFirstInlandNarrowEdge
import N18.Radial.ChartFirstInlandWarm
import N18.Radial.ChartTinyArchStar
import N18.Radial.ChartTinyArchPearl
import N18.Radial.ChartTinyArchBayGrids
import N18.Radial.ChartTinyArchDock
import N18.Radial.ChartTinyArchTideProfile

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


open Tiny.Arch
open Tiny.Pole N18.Radial.TinyNative.Delta

namespace EdgeSetA
open Cruise
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

open Starter (pieces)

def routeIce (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-1) (h/2) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces (n-2) 24 (9/100*(u/60000:ℚ)) (1/10) ++ pieces (n-3) 18 (1/10) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-2) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces 4 36 (9/100*(u/60000:ℚ)) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 6 0 (1/40) ++ pieces 3 5 (1/40) (1/20) ++
      pieces 2 15 (1/20) B.span


open Starter (pieces)

def routeTrace (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces n (h*2/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces (n-1) 48 (9/100*(u/60000:ℚ)) (1/10) ++ pieces (n-3) 18 (1/10) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-2) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces 4 36 (9/100*(u/60000:ℚ)) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 6 0 (1/40) ++ pieces 3 5 (1/40) (1/20) ++
      pieces 2 15 (1/20) B.span


open Starter (pieces)

def routeDeck (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-2) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-3) (h/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces (n-2) 24 (9/100*(u/60000:ℚ)) (1/10) ++ pieces (n-3) 18 (1/10) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-2) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces 4 36 (9/100*(u/60000:ℚ)) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 6 0 (1/40) ++ pieces 3 5 (1/40) (1/20) ++
      pieces 2 15 (1/20) B.span


def large : List Prism.Profile := [⟨starWarm,starDiagonal 0,[]⟩,⟨starWarm,starDiagonal 0,starSegments⟩,⟨pearlWarm,pearlDiagonal 0,pearlSegments⟩ ,
  ⟨(create fun i => TinyNative.Delta.entry starWarm i / 32),starDiagonal 0,[]⟩,
  ⟨(create fun i => TinyNative.Delta.entry starWarm i / 4096),starDiagonal 0,[]⟩,
  ⟨(First.Inland.Arch.warmValues #[3125351913,41393457293,139787054634,31830074107,45250646727,59218379779,15764241346,17831769423,33073038891,17126989749,13660485990,18205531612,419154234995,514471396547,607328050429,340776903130,437236285447,615372910624,73915381425,85373498481,144717188019,210655415153,263682197892,347911490090,433337875091,702346168397,1000000000000,1335855457,87924040542,332506995623,3548075508,53137398701,179925860468,6797157140,37331378414,114530303314,11179907804,29020505382,79664909451,27785725506,34222830699,67697522351,29121961924,34155102165,55340815314,34196621080,40250605443,50028250098,565457405,702487713,839518024,1508998,2812083,4573410,2218950,2702769,3186400,37817475,44566479,51315474,2211970,2702093,3192125,1364824,3550691,6566171]),starDiagonal 0,[]⟩]

def middle : List Prism.Profile := [⟨tippetWarm,tippetDiagonal 0,[]⟩,⟨tippetWarm,tippetDiagonal 0,tippetSegments⟩,⟨loftWarm,loftDiagonal 0,loftSegments⟩,⟨poolWarm,poolDiagonal 0,poolSegments⟩ ,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 16),tippetDiagonal 0,[]⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 16),tippetDiagonal 0,tippetSegments⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 512),tippetDiagonal 0,[]⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 512),tippetDiagonal 0,tippetSegments⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 16384),tippetDiagonal 0,[]⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 16384),tippetDiagonal 0,tippetSegments⟩,
  ⟨(First.Inland.Arch.warmValues #[3125351913,41393457293,139787054634,31830074107,45250646727,59218379779,15764241346,17831769423,33073038891,17126989749,13660485990,18205531612,419154234995,514471396547,607328050429,340776903130,437236285447,615372910624,73915381425,85373498481,144717188019,210655415153,263682197892,347911490090,433337875091,702346168397,1000000000000,1335855457,87924040542,332506995623,3548075508,53137398701,179925860468,6797157140,37331378414,114530303314,11179907804,29020505382,79664909451,27785725506,34222830699,67697522351,29121961924,34155102165,55340815314,34196621080,40250605443,50028250098,565457405,702487713,839518024,1508998,2812083,4573410,2218950,2702769,3186400,37817475,44566479,51315474,2211970,2702093,3192125,1364824,3550691,6566171]),tippetDiagonal 0,[]⟩]

def deep : List Prism.Profile := [⟨tippetWarm,tippetDiagonal 0,[]⟩,⟨tippetWarm,tippetDiagonal 0,tippetSegments⟩,⟨loftWarm,loftDiagonal 0,loftSegments⟩,⟨poolWarm,poolDiagonal 0,poolSegments⟩ ,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 16),tippetDiagonal 0,[]⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 16),tippetDiagonal 0,tippetSegments⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 512),tippetDiagonal 0,[]⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 512),tippetDiagonal 0,tippetSegments⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 16384),tippetDiagonal 0,[]⟩,
  ⟨(create fun i => TinyNative.Delta.entry tippetWarm i / 16384),tippetDiagonal 0,tippetSegments⟩,
  ⟨(First.Inland.Arch.warmValues #[3125351913,41393457293,139787054634,31830074107,45250646727,59218379779,15764241346,17831769423,33073038891,17126989749,13660485990,18205531612,419154234995,514471396547,607328050429,340776903130,437236285447,615372910624,73915381425,85373498481,144717188019,210655415153,263682197892,347911490090,433337875091,702346168397,1000000000000,1335855457,87924040542,332506995623,3548075508,53137398701,179925860468,6797157140,37331378414,114530303314,11179907804,29020505382,79664909451,27785725506,34222830699,67697522351,29121961924,34155102165,55340815314,34196621080,40250605443,50028250098,565457405,702487713,839518024,1508998,2812083,4573410,2218950,2702769,3186400,37817475,44566479,51315474,2211970,2702093,3192125,1364824,3550691,6566171]),tippetDiagonal 0,[]⟩,
  ⟨(First.Inland.Arch.warmValues #[3125351683,41403647518,139833027020,31658547675,45039328880,58967526006,15724775404,17783208665,33021882211,17123635289,13656405001,18201767121,416594164269,511280924607,603514999819,339426294418,435716040950,613726845997,74237312769,85723073905,145117519041,210530127533,264008649299,348802406935,433797055825,702393453423,1000000000000,1335855273,87966929334,332676743816,3548075284,53154178300,179994108356,6797163555,37340679401,114569276513,11179907643,29027475301,79693436314,27792836079,34233298910,67724048669,29131235076,34167505723,55364350011,34210412428,40268066558,50051155916,565621186,702692439,839763695,1508995,2812080,4573406,2218946,2702764,3186395,37817472,44566476,51315471,2211968,2702090,3192122,1364822,3550690,6566170]),tippetDiagonal 0,[]⟩]

def other : List Prism.Profile := [⟨pearlWarm,pearlDiagonal 0,[]⟩,⟨pearlWarm,pearlDiagonal 0,pearlSegments⟩,⟨starWarm,starDiagonal 0,starSegments⟩,⟨tippetWarm,tippetDiagonal 0,tippetSegments⟩ ,
  ⟨(create fun i => TinyNative.Delta.entry pearlWarm i / 32),pearlDiagonal 0,[]⟩,
  ⟨(create fun i => TinyNative.Delta.entry pearlWarm i / 4096),pearlDiagonal 0,[]⟩,
  ⟨(First.Inland.Arch.warmValues #[3125351913,41393457293,139787054634,31830074107,45250646727,59218379779,15764241346,17831769423,33073038891,17126989749,13660485990,18205531612,419154234995,514471396547,607328050429,340776903130,437236285447,615372910624,73915381425,85373498481,144717188019,210655415153,263682197892,347911490090,433337875091,702346168397,1000000000000,1335855457,87924040542,332506995623,3548075508,53137398701,179925860468,6797157140,37331378414,114530303314,11179907804,29020505382,79664909451,27785725506,34222830699,67697522351,29121961924,34155102165,55340815314,34196621080,40250605443,50028250098,565457405,702487713,839518024,1508998,2812083,4573410,2218950,2702769,3186400,37817475,44566479,51315474,2211970,2702093,3192125,1364824,3550691,6566171]),pearlDiagonal 0,[]⟩]

structure Rule where
  course : ℚ → ℕ → ℕ → Route
  n : ℕ
  h : ℕ
  steps : ℕ
  turns : ℕ
  plan : SprayCheck.Plan
  pay : ℕ
  table : List Prism.Profile
  split : ℕ

def Rule.apply (r : Rule) (u d e : ℕ) : NarrowEdge.Trial :=
  let ends := (List.range r.split).map fun j =>
    ((d:ℚ)*(r.split-j-1:ℕ)+(e:ℚ)*(j+1:ℕ))/r.split
  ⟨r.plan,Cruise.initial r.pay,r.table,
    Harbors.run r.course u r.n r.h r.steps r.turns ends⟩

def stages (u : ℕ) (rules : List Rule) : ℕ → List ℕ → List NarrowEdge.Segment
  | _, [] => []
  | d, e::es =>
    ⟨1000000-e,rules.map (fun r => r.apply u d e)⟩ :: stages u rules e es

end EdgeSetA

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball

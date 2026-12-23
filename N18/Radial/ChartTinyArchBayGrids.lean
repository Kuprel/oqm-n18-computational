import N18.Radial.ChartTinyArchDock
import N18.Radial.ChartTinyArchFirth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Harbors
open Starter
open Cruise

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def stream (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-2) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-3) (h/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces (n-3) 36 (9/100*(u/60000:ℚ)) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-2) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces 4 36 (9/100*(u/60000:ℚ)) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 6 0 (1/40) ++ pieces 3 5 (1/40) (1/20) ++
      pieces 2 15 (1/20) B.span

def sound (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-2) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-3) (h/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces (n-2) 16 (9/100*(u/60000:ℚ)) (1/20) ++ pieces (n-3) 24 (1/20) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-2) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces (n-2) 14 (9/100*(u/60000:ℚ)) (1/20) ++ pieces 5 24 (1/20) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 6 0 (1/40*(u/60000:ℚ)) ++ pieces 4 8 (1/40*(u/60000:ℚ)) (1/40) ++ pieces 3 5 (1/40) (1/20) ++
      pieces 4 18 (1/20) B.span

def reef (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-2) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-3) (h/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces (n-2) 16 (9/100*(u/60000:ℚ)) (1/20) ++ pieces (n-3) 24 (1/20) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-2) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces (n-2) 14 (9/100*(u/60000:ℚ)) (1/20) ++ pieces 5 24 (1/20) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 6 0 (1/40*(u/60000:ℚ)) ++ pieces 6 12 (1/40*(u/60000:ℚ)) (1/40) ++ pieces 6 11 (1/40) (1/20) ++
      pieces 5 10 (1/20) (7/100) ++ pieces 4 15 (7/100) B.span

def deep (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces (n-1) 14 (9/100*(u/60000:ℚ)) (9/50*(u/60000:ℚ)) ++ pieces (n-1) 24 (9/50*(u/60000:ℚ)) (1/20) ++ pieces (n-2) 28 (1/20) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-2) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces (n-1) 14 (9/100*(u/60000:ℚ)) (9/50*(u/60000:ℚ)) ++ pieces (n-1) 24 (9/50*(u/60000:ℚ)) (1/20) ++ pieces 6 30 (1/20) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 4 0 ((u/1000000:ℚ)/2) ++ pieces 6 4 ((u/1000000:ℚ)/2) (u/1000000:ℚ) ++
    pieces 6 4 (u/1000000:ℚ) (2*(u/1000000:ℚ)) ++ pieces 6 4 (2*(u/1000000:ℚ)) (4*(u/1000000:ℚ)) ++
    pieces 7 14 (4*(u/1000000:ℚ)) (1/20) ++ pieces 5 10 (1/20) (7/100) ++ pieces 4 15 (7/100) B.span

def lagoon (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces (n-1) 14 (9/100*(u/60000:ℚ)) (9/50*(u/60000:ℚ)) ++ pieces (n-1) 24 (9/50*(u/60000:ℚ)) (1/20) ++ pieces (n-2) 28 (1/20) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-2) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces (n-1) 14 (9/100*(u/60000:ℚ)) (9/50*(u/60000:ℚ)) ++ pieces (n-1) 24 (9/50*(u/60000:ℚ)) (1/20) ++ pieces 6 30 (1/20) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 6 0 (1/40*(u/60000:ℚ)) ++ pieces 6 12 (1/40*(u/60000:ℚ)) (1/40) ++ pieces 6 11 (1/40) (1/20) ++
      pieces 5 10 (1/20) (7/100) ++ pieces 4 15 (7/100) B.span

def lower (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces n 16 (9/100*(u/60000:ℚ)) (9/50*(u/60000:ℚ)) ++ pieces n 32 (9/50*(u/60000:ℚ)) (1/20) ++ pieces (n-2) 28 (1/20) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-1) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces n 16 (9/100*(u/60000:ℚ)) (9/50*(u/60000:ℚ)) ++ pieces n 32 (9/50*(u/60000:ℚ)) (1/20) ++ pieces 6 30 (1/20) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 6 4 0 ((u/1000000:ℚ)/2) ++ pieces 6 4 ((u/1000000:ℚ)/2) (u/1000000:ℚ) ++
    pieces 6 4 (u/1000000:ℚ) (2*(u/1000000:ℚ)) ++ pieces 6 4 (2*(u/1000000:ℚ)) (4*(u/1000000:ℚ)) ++
    pieces 7 18 (4*(u/1000000:ℚ)) (1/20) ++ pieces 6 10 (1/20) (7/100) ++ pieces 4 15 (7/100) B.span

def rise (u : ℚ) (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/7) 0 (1/250*(u/60000:ℚ)) ++ pieces (n+1) (h/6) (1/250*(u/60000:ℚ)) (3/250*(u/60000:ℚ)) ++ pieces n (h/4) (3/250*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/4) (3/100*(u/60000:ℚ)) (9/200*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (9/200*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++
      pieces n 16 (9/100*(u/60000:ℚ)) (9/50*(u/60000:ℚ)) ++ pieces n 32 (9/50*(u/60000:ℚ)) (1/20) ++ pieces (n-2) 28 (1/20) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100*(u/60000:ℚ)) ++ pieces (n+1) (h/4) (1/100*(u/60000:ℚ)) (3/100*(u/60000:ℚ)) ++ pieces (n-1) (h/3) (3/100*(u/60000:ℚ)) (1/20*(u/60000:ℚ)) ++
      pieces (n-1) (h/2) (1/20*(u/60000:ℚ)) (9/100*(u/60000:ℚ)) ++ pieces n 16 (9/100*(u/60000:ℚ)) (9/50*(u/60000:ℚ)) ++ pieces n 32 (9/50*(u/60000:ℚ)) (1/20) ++ pieces 6 30 (1/20) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 7 5 0 ((u/1000000:ℚ)/2) ++ pieces 7 5 ((u/1000000:ℚ)/2) (u/1000000:ℚ) ++
    pieces 7 5 (u/1000000:ℚ) (2*(u/1000000:ℚ)) ++ pieces 7 5 (2*(u/1000000:ℚ)) (4*(u/1000000:ℚ)) ++
    pieces 7 18 (4*(u/1000000:ℚ)) (1/20) ++ pieces 6 10 (1/20) (7/100) ++ pieces 4 15 (7/100) B.span


def run (route : ℚ → ℕ → ℕ → Route) (u : ℚ) (n h j k : ℕ) (stops : List ℚ) : List RunRow :=
  let board := route u n h
  stops.map (fun b => ⟨b,board,j,k,capeWarm⟩)

end Harbors
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchMainsail

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Tide.Narrow
open Quick Fleet
open Ribbon (Fan)
set_option maxHeartbeats 950000

structure Arcs where
  north : Array (List Arc)
  south : Array (List Arc)

def rows (f : Fan) (b : Bool) :=
  Array.ofFn fun n : Fin 12 => Ribbon.marks f b n.val

def build (f : Fan) : Arcs := ⟨rows f true,rows f false⟩

def choose (f : Fan) (v : Arcs) (b : Bool) (n : ℕ) :=
  let a := if b then v.north else v.south
  if h : n < a.size then a[n] else Ribbon.marks f b n

theorem choose_eq (f : Fan) (b : Bool) (n : ℕ) :
    choose f (build f) b n = Ribbon.marks f b n := by
  cases b <;> simp only [choose,build,Bool.false_eq_true,if_false,if_true] <;>
    split <;> simp [rows]

def strip (f : Fan) (v : Arcs) (g : Base) (q : ℚ) (a : Corridor) :=
  a.spans.flatMap fun s =>
    let x := Strata.prepare g ⟨a.k,a.b,a.pos,TinyNative.Delta.arc 0 0⟩ s.l (q*s.u)
    (choose f v a.b s.n).map fun w =>
      Ketch.tile g x ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩

def board (f : Fan) (v : Arcs) (d : Desk) :=
  d.lanes.flatMap (strip f v d.frame (Fjord.stretch d.frame))

theorem strip_eq (f : Fan) (g : Base) (q : ℚ) :
    strip f (build f) g q = Rise.strip f g q := by
  funext a
  simp only [strip,Rise.strip,choose_eq]

theorem board_eq (f : Fan) (d : Desk) : board f (build f) d = Rise.board f d := by
  simp only [board,Rise.board,strip_eq]

end Tide.Narrow

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

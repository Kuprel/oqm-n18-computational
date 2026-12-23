import N18.Radial.ChartMidWeight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

def Strip.signed {k : ℕ} (L : Strip) (dual : Bool) (B : Block 88 (k+1)) :
    Block 8 (k+1) :=
  fun i j => if dual then -B (L.slot i) j else B (L.slot i) j

theorem Strip.signed_eq {k : ℕ} (L : Strip) (dual : Bool) (B : Block 88 (k+1)) :
    L.affine dual (shellReal B) = shellReal (L.signed dual B) := by
  funext i j
  cases dual <;> simp [affine,signed,shellReal]

structure Ticket where
  norm : ℤ
  area : ℤ
  d : ℤ
  a : ℤ
  flip : Bool
  deriving Repr, DecidableEq

def Ticket.issue (A : Affine) (J : Limit.Joint) (E : Edges) (X : Summary)
    (f : Bool) (d : ℤ) : Ticket :=
  let m := Limit.threshold A J E X f
  ⟨Limit.total A,E.areaI,d,Limit.weight E.areaI d m,f⟩

def Ticket.quad (r : Ticket) (L : Strip) (G : Matrix9) :=
  cellQuad L (matrixReal G) (real gap) (real r.area) (1+price r.norm) (rate r.a)
    (price r.d) r.flip

def Strip.board {k : ℕ} (L : Strip) (dual : Bool) (B : Block 88 (k+1)) :=
  Affine.ofRows (L.signed dual B)

theorem Reliable.charge {k : ℕ} {P : Pane} {E : Edges} {w : Site} {L : Strip}
    {X : Summary} {d : ℤ} (g : Reliable w L P X E)
    (p : P.Good) (h : E.Matches P 13) (l : P.within L) (hw : w.Valid)
    (dual : Bool) (B : Block 88 (k+1)) (f : Bool) (hd : 0 < d) :
    let t := Ticket.issue (L.board dual B) (Limit.joint L E) E X f d
    Prices w (points dual (shellReal B)) L.straight L.positive P.region (t.quad L X.matrix) := by
  let A := L.board dual B
  let J := Limit.joint L E
  have r := Limit.rows (L.signed dual B)
  have v := Limit.checked p h L (L.signed dual B) f
  rw [← L.signed_eq] at r v
  have b := g.choose_spec.1.area
  have t : 0 < price d := div_pos (by exact_mod_cast hd) price_pos
  have a := Limit.weight_ok hd E.areaI (Limit.threshold A J E X f)
  have q := factor_increases t (Limit.ceiling p h A J X f)
  exact CellData.corner_prices g hw l r (by norm_num [Strip.jitter,real,unit]) v t
    ((mul_nonneg b.le (factor_nonnegative t _)).trans a)
    ((mul_le_mul_of_nonneg_left q b.le).trans a)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

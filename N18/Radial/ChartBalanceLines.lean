import N18.Radial.ChartBalanceActive

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Bank Chart.Lattice
open N18.Interpolation.LabelLaw.Ball.Offers (Patch lowPairs)

structure Line where
  base : ℚ
  slope : ℚ

def Line.val (l : Line) (z : ℝ) := (l.base:ℝ) + l.slope*z

def line (x y u v : ℚ) : Line :=
  let a := (v-u)/(y-x)
  ⟨u-a*x,a⟩

def segment (ps : List Patch) (i j : Fin 22) :=
  line (catalogue i).m (catalogue j).m (sumInc i ps) (sumInc j ps)

def income (A B : Line) (k z : ℝ) := (1-k)*A.val z + k*B.val z

theorem line_val (x y u v : ℚ) (z : ℝ) :
    (line x y u v).val z = (u:ℝ) + ((v:ℝ)-u)*((y:ℝ)-x)⁻¹*(z-x) := by
  simp only [line,Line.val,Rat.cast_sub,Rat.cast_mul,Rat.cast_inv,div_eq_mul_inv]
  ring

theorem income_val (D : Zone) (d : ℝ) (ps : List Patch) (s b : Bool)
    (k : Fin 13) (y : Box.Point) :
    (D.incidence d ps s b k).val y =
      income (segment lowPairs (startId s b k) (nextId s b k))
        (segment ps (startId s b k) (nextId s b k)) (D.c.val y/d) (D.α.sin.val y) := by
  simp only [Zone.incidence,Jet.interpolate_val,Zone.lat_val,Zone.knot_val,
    Zone.knotSlope,Zone.gapInv,Lattice.low,Lattice.high,blend,income,segment,line_val,
    div_eq_mul_inv]
  ring

theorem take_val (D : Zone) (a : Bool) (d : ℝ) (hd : d ≠ 0) (q : Ball.Data)
    (s b : Bool) (y : Box.Point) :
    (D.signed q d s b a).val y = take (source D.u) q s b d (D.c.val y/d)
      (D.α.sin.val y) (D.offset a y) ((D.X a).val y) ((D.U a).val y) := by
  have e : D.c.val y/d*(1+d*D.offset a y) = D.c.val y/d+D.c.val y*D.offset a y := by
    field_simp
  simp only [Zone.signed,Jet.scale,Zone.combined,Jet.add,Jet.mul,Zone.mix,Jet.sub_val,
    Zone.fraction,Jet.const,Poly.atJet,Jet.comp,Zone.cross,Zone.offset,take,response,Three.eval]
  unfold Zone.offset at e
  rw [e]
  simp only [div_eq_mul_inv]
  ring

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

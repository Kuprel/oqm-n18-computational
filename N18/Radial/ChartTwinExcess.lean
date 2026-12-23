import N18.Radial.ChartTwinTables

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Twin

def readLine (L : Line) (Z : Interval) :=
  (coefficient L.base).add ((coefficient L.slope).mul Z)

theorem readLine_ok (L : Line) {Z : Interval} {z : ℝ} (hz : Z.Holds z) :
    (readLine L Z).Holds (L.val z) :=
  (coefficient_ok _).add ((coefficient_ok _).mul hz)

def surplus (C : Context) (x r y u k z t : ℝ) :=
  C.available k z - (C.ask k z t x r + C.ask k z (-t) y u)

def excess (C : Context) (A B : Amount) (K Z T : Interval) :=
  let w := (coefficient C.d).mul T
  let lo := (readLine C.left Z).sub ((A.first Z).add (B.first Z))
  let hi := (readLine C.right Z).sub
    (((one.add w).mul (A.last Z)).add ((one.sub w).mul (B.last Z)))
  ((one.sub K).mul lo).add (K.mul hi)

theorem revalue {X : Interval} {x y : ℝ} (h : X.Holds x) (e : x = y) : X.Holds y :=
  e ▸ h

theorem excess_ok {C : Context} {A B : Amount} {K Z T : Interval} {x r y u k z t : ℝ}
    (a : A.Holds C x r) (b : B.Holds C y u) (hk : K.Holds k) (hz : Z.Holds z)
    (ht : T.Holds t) : (excess C A B K Z T).Holds (surplus C x r y u k z t) := by
  have w := (coefficient_ok C.d).mul ht
  have l := (readLine_ok C.left hz).sub ((a.first hz).add (b.first hz))
  have h := (readLine_ok C.right hz).sub
    (((one_ok.add w).mul (a.last hz)).add ((one_ok.sub w).mul (b.last hz)))
  have q := ((one_ok.sub hk).mul l).add (hk.mul h)
  refine revalue q ?_
  unfold surplus Context.available income Context.ask take
  ring

end Twin
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTwinAngle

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
open Fixed.Series (Table)

structure Tables where
  p : Fixed.Series.Table
  u : Fixed.Series.Table
  q : Fixed.Series.Table
  v : Fixed.Series.Table

def stages : List ℕ := [80,80,75,61,45,30,21,16,12]

def tables (C : Context) : Tables :=
  ⟨Table.build stages C.p.K,Table.build stages C.p.L,
    Table.build stages C.q.K,Table.build stages C.q.L⟩

structure Amount where
  p : Interval
  u : Interval
  q : Interval
  v : Interval

def Tables.read (F : Tables) (b : Bool) (X : Interval) : Amount :=
  let f (t : Fixed.Series.Table) := (t.query true X).flip b
  ⟨f F.p,f F.u,f F.q,f F.v⟩

def Amount.first (A : Amount) (z : Interval) := A.p.add (z.mul A.u)
def Amount.last (A : Amount) (z : Interval) := A.q.add (z.mul A.v)

structure Amount.Holds (A : Amount) (C : Context) (x r : ℝ) : Prop where
  first : ∀ {Z z}, Interval.Holds Z z → (A.first Z).Holds (response C.p C.s C.b x z r)
  last : ∀ {Z z}, Interval.Holds Z z → (A.last Z).Holds (response C.q C.s C.b x z r)

theorem extra_response {p : Ball.Data} {b : Bool} {x z r : ℝ} {P Q Z : Interval}
    (hp : P.Holds (sign b*Power.val x p.K)) (hq : Q.Holds (sign b*Power.val x p.L))
    (hz : Z.Holds z) :
    (P.add (Z.mul Q)).Holds (response p false b x z r) := by
  rw [response_eq]
  simpa only [Three.ofData,Bool.false_eq_true,if_false,Power.val,mul_zero,add_zero] using
    hp.add (hz.mul hq)

theorem read_ok {C : Context} (s : C.s = false) {X : Interval} {x : ℝ} (r : ℝ)
    (hx : X.Holds x) (u : |x| ≤ 1) :
    ((tables C).read C.b X).Holds C x r := by
  have k (p : Power.P) := ((Table.build_ok stages p).query true hx (abs_le.mp u)).flip C.b
  constructor
  · intro Z z hz
    rw [s]
    exact extra_response (k C.p.K) (k C.p.L) hz
  · intro Z z hz
    rw [s]
    exact extra_response (k C.q.K) (k C.q.L) hz

end Twin
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartCellBounds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


/-- Each coefficient may depend on the evaluation point. This also allows
a high degree tail to be replaced by a single interval. -/
def Covers : List Interval → ℝ → ℝ → Prop
  | [],_,y => y = 0
  | a::p,x,y => ∃ b c, a.Holds b ∧ Covers p x c ∧ y = b+x*c

def evaluate (x : Interval) : List Interval → Interval
  | [] => block 0
  | a::p => a.add (x.mul (evaluate x p))

def coefficient (q : ℚ) := Interval.ratio q.num q.den

def encode (n : ℤ) (p : Power.P) : List Interval :=
  p.map (fun c => coefficient (n*c))

theorem coefficient_ok (q : ℚ) : (coefficient q).Holds q := by
  rw [coefficient,Rat.cast_def]
  simpa only [Int.cast_natCast] using Interval.ratio_ok q.num (show 0 < (q.den:ℤ) by
    exact_mod_cast q.den_pos)

theorem encode_ok (n : ℤ) (p : Power.P) (x : ℝ) :
    Covers (encode n p) x ((n:ℝ)*Power.val x p) := by
  induction p with
  | nil => simp [Covers,encode,Power.val]
  | cons a p ih =>
    refine ⟨_,_,coefficient_ok (n*a),ih,?_⟩
    rw [Power.val,Rat.cast_mul,Rat.cast_intCast]
    ring

theorem evaluate_ok {p : List Interval} {x y : ℝ} {X : Interval}
    (hx : X.Holds x) (h : Covers p x y) : (evaluate X p).Holds y := by
  induction p generalizing y with
  | nil =>
    rw [Covers] at h
    rw [h]
    exact_mod_cast block_ok 0
  | cons a p ih =>
    obtain ⟨b,c,hb,hc,rfl⟩ := h
    exact hb.add (hx.mul (ih hc))

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball

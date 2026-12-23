import N18.Radial.ChartTwoBox

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


def ordinaryLimit : ℚ := 2/5

def ordinaryLeaf (S : Sample Interval) :=
  let top (p z u : Interval) := below ((p.add (full.mul z)).add (eitherSign.mul u))
    (coefficient ordinaryLimit)
  top S.p S.z S.u && top S.q S.y S.v

def Tight (C : Context) (x z r : ℝ) :=
  response C.p C.s C.b x z r ≤ (ordinaryLimit:ℝ) ∧
  response C.q C.s C.b x z r ≤ (ordinaryLimit:ℝ)

theorem ordinaryLeaf_ok {S : Sample Interval} {C : Context} {x z r : ℝ}
    (hs : S.Holds (Sample.atX C x)) (hz : z ∈ Icc (0:ℝ) 1)
    (hr : |r| ≤ 1) (p : ordinaryLeaf S = true) : Tight C x z r := by
  obtain ⟨l,m⟩ := (Bool.and_eq_true _ _).mp p
  rw [Tight,response_eq,response_eq]
  exact ⟨below_ok l ((hs.p.add ((full_ok hz).mul hs.z)).add ((eitherSign_ok hr).mul hs.u))
      (coefficient_ok _),
    below_ok m ((hs.q.add ((full_ok hz).mul hs.y)).add ((eitherSign_ok hr).mul hs.v))
      (coefficient_ok _)⟩

def narrow : List ℕ → Sample SeriesData → Bool
  | [],V => ordinaryLeaf V.box
  | i::is,V => ordinaryLeaf V.box || (narrow is (V.refine false i) && narrow is (V.refine true i))

theorem narrow_ok {C : Context} {t x z r : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (hr : |r| ≤ 1)
    {V : Sample SeriesData} (hs : V.Encodes t (Sample.atX C x))
    {ks : List ℕ} (p : narrow ks V = true) : Tight C x z r := by
  induction ks generalizing t V with
  | nil =>
    rw [narrow] at p
    exact ordinaryLeaf_ok (hs.box_ok ht) hz hr p
  | cons i is ih =>
    rw [narrow,Bool.or_eq_true,Bool.and_eq_true] at p
    rcases p with q|⟨l,m⟩
    · exact ordinaryLeaf_ok (hs.box_ok ht) hz hr q
    obtain ⟨b,h⟩ := choose_zoom ht
    cases b
    · exact ih h (hs.refine _ _ h) l
    · exact ih h (hs.refine _ _ h) m

def quarter (C : Context) :=
  narrow [55,45,36,26,21,16,13] (((seed C false).refine false 80).refine false 72)

theorem quarter_ok {C : Context} {x z r : ℝ}
    (hx : x ∈ Icc (0:ℝ) (1/4)) (hz : z ∈ Icc (0:ℝ) 1) (hr : |r| ≤ 1)
    (p : quarter C = true) : Tight C x z r := by
  have a : zoom false x ∈ Icc (0:ℝ) 1 := by
    change 2*x ∈ Icc (0:ℝ) 1
    constructor <;> linarith only [hx.1,hx.2]
  have b : zoom false (zoom false x) ∈ Icc (0:ℝ) 1 := by
    change 2*(2*x) ∈ Icc (0:ℝ) 1
    constructor <;> linarith only [hx.1,hx.2]
  exact narrow_ok b hz hr (((seed_ok C false x).refine _ 80 a).refine _ 72 b) p

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartBalanceEntry

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Entry

def accept (E : Entry) (l h j : ℤ) := (E.adjust j).check l h

def check (B : Arc Entry) (l h j : ℤ) :=
  decide (0 ≤ j) && B.lo.accept l h j && B.mid.accept l h j && B.hi.accept l h j

def guide (E : Entry) (A : Form ℤ) (l h : ℤ) :=
  if A.e ≤ 0 then Ordering.lt else
  let z := if 0 < A.u then max l (min h ((-A.v * unit)/(2*A.u))) else
    if 0 ≤ A.u*(l+h)+A.v*unit then l else h
  let r := -(A.c*unit+A.d*z)/(2*A.e)
  let g := (r^2+z^2+(E.xx.a-unit)*unit)*unit-(E.x.a+E.x.b)*z*r
  if 0 ≤ g then Ordering.lt else Ordering.gt

def trial (E : Entry) (l h j : ℤ) :=
  let A := E.adjust j
  let X := A.least true
  if X.test l h then
    let Y := A.least false
    if Y.test l h then Ordering.eq else E.guide Y l h
  else E.guide X l h

def next (B : Arc Entry) (l h j : ℤ) :=
  match B.lo.trial l h j with
  | .eq => match B.hi.trial l h j with
    | .eq => B.mid.trial l h j
    | x => x
  | x => x

def search (B : Arc Entry) (l h : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0,a,b => (a+b)/2
  | n+1,a,b =>
    let j := (a+b)/2
    match next B l h j with
    | .lt => search B l h n (j+1) b
    | .gt => search B l h n a (j-1)
    | .eq => j

def prove (B : Arc Entry) (l h : ℤ) :=
  if check B l h 0 then true else check B l h (search B l h 22 1 (4*unit))

theorem proved {B : Arc Entry} {l h : ℤ} (p : prove B l h = true) :
    ∃ j, 0 ≤ j ∧ B.lo.accept l h j = true ∧ B.mid.accept l h j = true ∧
      B.hi.accept l h j = true := by
  have e : ∃ j, check B l h j = true := by
    rw [prove] at p
    split at p
    · exact ⟨0,by assumption⟩
    · exact ⟨_,p⟩
  obtain ⟨j,q⟩ := e
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨j,q.1.1.1,q.1.1.2,q.1.2,q.2⟩

end Entry
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

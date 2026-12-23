import N18.Radial.ChartTwinPay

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

def branch (X : Interval) (f : Interval → Bool) :=
  let j := (X.a+X.b)/2
  f ⟨X.a,j⟩ && f ⟨j,X.b⟩

theorem branch_ok {X : Interval} {x : ℝ} {f : Interval → Bool}
    (hx : X.Holds x) (h : branch X f = true) :
    ∃ Y, Interval.Holds Y x ∧ f Y = true := by
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp h
  rcases le_total x (real ((X.a+X.b)/2)) with u|u
  · exact ⟨⟨X.a,(X.a+X.b)/2⟩,⟨hx.1,u⟩,l⟩
  · exact ⟨⟨(X.a+X.b)/2,X.b⟩,⟨u,hx.2⟩,r⟩

inductive Cut where
  | pair
  | latitude
  | scale

def grow (C : Context) (F : Tables) :
    List Cut → Interval → Interval → Interval → Interval → Bool
  | [],K,Z,X,Y => node C F K Z X Y
  | i::is,K,Z,X,Y => node C F K Z X Y ||
      match i with
      | .pair => branch X fun P => branch Y fun Q => grow C F is K Z P Q
      | .latitude => branch Z fun P => grow C F is K P X Y
      | .scale => branch K fun P => grow C F is P Z X Y

theorem grow_ok {C : Context} {k z t x r y u : ℝ} (w : Instance C k z t x r y u)
    {K Z X Y : Interval} (hk : K.Holds k) (hz : Z.Holds z) (hx : X.Holds x)
    (hy : Y.Holds y) {cuts : List Cut} (h : grow C (tables C) cuts K Z X Y = true) :
    (C.margin:ℝ) ≤ surplus C x r y u k z t := by
  induction cuts generalizing K Z X Y with
  | nil =>
    rw [grow] at h
    exact node_ok w hk hz hx hy h
  | cons i is ih =>
    cases i <;> rw [grow,Bool.or_eq_true] at h <;> rcases h with h|h
    all_goals try exact node_ok w hk hz hx hy h
    · obtain ⟨P,hp,v⟩ := branch_ok hx h
      obtain ⟨Q,hq,u⟩ := branch_ok hy v
      exact ih hk hz hp hq u
    · obtain ⟨P,hp,v⟩ := branch_ok hz h
      exact ih hk hp hx hy v
    · obtain ⟨P,hp,v⟩ := branch_ok hk h
      exact ih hp hz hx hy v

end Twin
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

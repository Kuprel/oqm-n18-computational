import N18.Radial.ChartIncidence

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart
open Mesh Real N18.Interpolation.LabelLaw.Ball.Offers

def entry (q : Patch) (s b : Bool) (z : ℝ) :=
  (if (s,b)=(true,true) then q.total*q.v.mass*Hats.hat q.u.l q.u.m q.u.r z else 0) +
  (if (s,b)=(q.straight,q.positive) then q.total*q.u.mass*Hats.hat q.v.l q.v.m q.v.r z else 0)

def tally : List Patch → Bool → Bool → ℝ → ℝ
  | [],_,_,_ => 0
  | q::ps,s,b,z => entry q s b z + tally ps s b z

theorem tally_eq {ps : List Patch} (hp : ps.all Patch.check = true) (k s b : Bool) (R : Frame) :
    listIncidence k ps ((R,s),b) = tally ps s b (sin (latitude R)) := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    rw [listIncidence,tally,q.incidence_eq hp.1,ih hp.2,latitude_eq]
    rfl

def incidenceField (r : ℝ) (ps : List Patch) (s b : Bool) (z : ℝ) :=
  blend r (tally lowPairs s b z) (tally ps s b z)

def difference (r : ℝ) (ps : List Patch) (F : Field) : Field :=
  fun s b α φ => incidenceField r ps s b (sin α) - F s b α φ

theorem slack_rep {ps : List Patch} (hp : ps.all Patch.check = true)
    {d : Table → ℝ} {F : Field} (hd : Represents d F) (r : ℝ) :
    Represents (N18.Interpolation.LabelLaw.Ball.Offers.slack r ps d) (difference r ps F) := by
  intro R hR s b
  rw [N18.Interpolation.LabelLaw.Ball.Offers.slack,N18.Interpolation.LabelLaw.Ball.Offers.incidence,hd R hR,
    tally_eq ((Bool.and_eq_true _ _).mp low_check).1,tally_eq hp]
  rfl

end Chart
end
end N18.Interpolation.LabelLaw.Ball

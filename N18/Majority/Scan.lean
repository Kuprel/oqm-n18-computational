import N18.Majority.Folding
import N18.Majority.Balance

/-! # Attaching cut fractions to a row of the integer checker -/
noncomputable section
namespace N18.Majority
open Wheel Mean
open Harmonic (Ray H)

structure Scan (m : ℕ) where
  rs : List Ray
  hat : Hat
  full : Bool
  price : ℕ → ℕ
  share : CircleIx m → ℝ

namespace Scan
variable {m : ℕ} (a : Scan m)

def fee (i : CircleIx m) := a.price i.val

def pick (s : Bool) (i : CircleIx m) : Pick :=
  ⟨⟨mkNode (raw a.rs i),a.fee i⟩,first i,second i,a.share (i+opposite m s)⟩

def strip (s : Bool) : Strip :=
  ⟨a.hat, (List.range (rowLength m a.full)).map fun k : ℕ => a.pick s k⟩

structure Ok (a : Scan m) : Prop where
  aligned : Compass.aligned m a.rs = true
  width : 0 < a.hat.span
  height : ∀ i, a.fee i ≤ 12*H
  range : UnitRange a.share
  mirFee : a.full = false → ∀ i, a.fee (refl i) = a.fee i
  mirPart : a.full = false → ∀ i, a.share (refl i) = a.share i

variable [NeZero m]
omit [NeZero m] in
theorem length_le : rowLength m a.full ≤ 4*m := by unfold rowLength;split <;> omega

variable {a : Scan m}
theorem Ok.pickOk (h : a.Ok) (s : Bool) (i : CircleIx m) : (a.pick s i).Ok := by
  have hn := (Compass.shape h.aligned).1
  obtain ⟨r,u,v⟩ := ray_checked h.aligned i
  exact ⟨(h.range _).1,(h.range _).2,h.height i,rfl,r,Compass.X_le hn _,Compass.Y_le hn _,u,v⟩

theorem Ok.stripOk (h : a.Ok) (s : Bool) : (a.strip s).Ok := by
  have hn := Compass.shape h.aligned
  refine ⟨?_,?_,h.width,?_⟩
  · simp only [strip,List.length_map,List.length_range,rowLength]
    split <;> omega
  · simp only [strip,List.length_map,List.length_range]
    have := a.length_le
    omega
  · intro p hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact h.pickOk _ _

theorem Ok.even (h : a.Ok) (s : Bool) (hf : a.full = false) (i : CircleIx m) :
    a.pick s (refl i) = a.pick s i := by
  simp only [pick,raw,folded_refl,first_refl,second_refl,h.mirFee hf,← refl_opposite,h.mirPart hf]

theorem Ok.average (h : a.Ok) (s : Bool) (f : Pick → ℝ) :
    (a.strip s).avg f = a.hat.weight * equip _ (fun i => f (a.pick s i)) := by
  simp only [Strip.avg,Strip.scale,strip,List.length_map,List.length_range,total_indices]
  exact whole _ (f:=fun i => f (a.pick s i)) (fun hf i => congrArg f (h.even _ hf i)) _

theorem Ok.mass (h : a.Ok) (s : Bool) (j : Place) :
    (a.strip s).avg (fun p => (a.strip s).feat p j) = a.hat.weight*a.hat.hat j.1/4 := by
  rw [h.average]
  change a.hat.weight * equip _ (fun i => features i j.2 * a.hat.hat j.1) = _
  rw [Mean.right,features_avg]
  ring

theorem Ok.due (h : a.Ok) (s : Bool) :
    (a.strip s).avg (fun p => p.cost*p.part) =
      a.hat.weight * equip _ (fun i => units (a.fee (i+opposite m s)) * a.share i) := by
  rw [h.average,← perm_add (fun i => (a.pick s i).cost*(a.pick s i).part) (opposite m s)]
  simp only [pick,Pick.cost,units,opposite_opposite]

theorem Ok.outside (h : a.Ok) (s : Bool) (j : Place) :
    (a.strip s).avg (fun p => (a.strip s).feat p j*p.part) =
    a.hat.weight * equip _ (fun i =>
      features (i+opposite m s) j.2 * a.hat.hat j.1 * a.share i) := by
  rw [h.average,← perm_add (fun i => (a.strip s).feat (a.pick s i) j*(a.pick s i).part) (opposite m s)]
  simp only [Strip.feat,strip,pick,Pick.f,features,opposite_opposite]

#print axioms Ok.outside
end Scan
end N18.Majority

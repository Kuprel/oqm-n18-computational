import N18.Majority.Selections

/-! # Total and restricted feature vectors in the physical angular frame -/
noncomputable section
namespace N18.Majority
open Wheel Mean
open Harmonic (total total_eq Dir SignPair)

theorem total_map {α β : Type} (g : α → β) (xs : List α) (f : β → ℝ) :
    total (xs.map g) f = total xs fun x => f (g x) := by simp [total,Function.comp_def]

theorem total_flat {α β : Type} (g : α → List β) (xs : List α) (f : β → ℝ) :
    total (xs.flatMap g) f = total xs fun x => total (g x) f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,Harmonic.total_cons,← ih]
    simp [total]

def permute (s : Bool) (i : Place) : Place := (i.1, i.2.1 != s, i.2.2)

@[simp] theorem permute_perm (s : Bool) (i : Place) : permute s (permute s i) = i := by
  rcases i with ⟨i,(_|_),t⟩ <;> cases s <;> rfl

def flipVec (s : Bool) (v : Vec) : Vec := fun i => v (permute s i)

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem opposite_features (s : Bool) (i : CircleIx m) (j : Place) :
    features (i+opposite m s) j.2 = features i (permute s j).2 := by
  rw [features,first_opposite,second_opposite]
  rcases j with ⟨k,(_|_),t⟩ <;> cases s <;> simp [permute,features,Harmonic.phi,Harmonic.sg]

def portionVec (p : Hat) (u : CircleIx m → ℝ) : Vec := fun j =>
  p.weight * equip _ fun i => features i j.2*p.hat j.1*u i

theorem Scan.Ok.vector {l : Scan m} (h : l.Ok) (s : Bool) (j : Place) :
    (l.strip s).avg (fun p => (l.strip s).feat p j*p.part) =
      portionVec l.hat l.share (permute s j) := by
  rw [h.outside,portionVec]
  simp only [opposite_features]
  rfl

namespace Design
variable (a : Design m n) (u : Selection)

def outN : Vec := fun j => total (windowsN a.g) fun w =>
  portionVec w.point.h (a.shareN u w) j
def outF : Vec := fun j => total (windowsF a.g) fun w => total families fun k =>
  portionVec (k.hat w.point) (a.shareF u w k) j

def inN := normN a.g - a.outN u
def inF := normF a.g - a.outF u

theorem knotsN (g : Spec) : northHats g = (windowsN g).map (fun w => w.point.h) := by
  unfold northHats windowsN
  conv_lhs => rw [← windows_points northY 0 g.ns]
  rw [List.map_map]
  rfl

theorem knotsF (g : Spec) : partnerHats g =
    (windowsF g).flatMap (fun w => families.map (fun k => k.hat w.point)) := by
  unfold partnerHats windowsF
  conv_lhs => rw [← windows_points tripleY 0 g.ts]
  rw [List.flatMap_map]
  rfl

variable {u} {v : Vertex} {d : Dir} (hv : v.law.Sane) (hd : Bounded d.pt) (hu : u.Ok)
include hv hd hu

omit [NeZero n] in
theorem massN : mass (a.listN v d u) = normN a.g := by
  funext j
  rw [mass,expect,listN,normN,reference,knotsN,total_map,total_map]
  exact total_eq _ fun w hw => (a.lineN_ok hv hd hu hw).mass _ _

omit [NeZero m] in
theorem massF : mass (a.listF v d u) = normF a.g := by
  funext j
  rw [mass,expect,listF,normF,reference,knotsF,total_flat,total_flat]
  refine total_eq _ fun w hw => ?_
  rw [total_map,total_map]
  exact total_eq _ fun k _ => (a.lineF_ok hv hd hu hw k).mass _ _

omit [NeZero n] in
theorem outsideN : outside (a.listN v d u) = flipVec d.flip (a.outN u) := by
  funext j
  rw [outside,expect,listN,flipVec,outN,total_map]
  exact total_eq _ fun w hw => (a.lineN_ok hv hd hu hw).vector _ _

omit [NeZero m] in
theorem outsideF : outside (a.listF v d u) = flipVec d.flip (a.outF u) := by
  funext j
  rw [outside,expect,listF,flipVec,outF,total_flat]
  refine total_eq _ fun w hw => ?_
  rw [total_map]
  exact total_eq _ fun k _ => (a.lineF_ok hv hd hu hw k).vector _ _

omit [NeZero n] in
theorem insideN : inside (a.listN v d u) = flipVec d.flip (a.inN u) := by
  rw [inside,a.massN hv hd hu,a.outsideN hv hd hu]
  rfl

omit [NeZero m] in
theorem insideF : inside (a.listF v d u) = flipVec d.flip (a.inF u) := by
  rw [inside,a.massF hv hd hu,a.outsideF hv hd hu]
  rfl

#print axioms insideN
#print axioms insideF
end Design
end N18.Majority

import N18.Radial.ChartMidWalk
import N18.Radial.ChartMidCertificate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate
open Chart.Lattice (Layout)

namespace Whole

def lower (dual : Bool) (a b : ℕ) : ℚ := if dual then 1-(b:ℚ)/10000 else (a:ℚ)/10000
def upper (dual : Bool) (a b : ℕ) : ℚ := if dual then 1-(a:ℚ)/10000 else (b:ℚ)/10000

theorem lower_eq (dual : Bool) (a b : ℕ) :
    (lower dual a b:ℝ) = Site.lower dual a b := by
  cases dual <;> simp [lower,Site.lower,massAt]

theorem upper_eq (dual : Bool) (a b : ℕ) :
    (upper dual a b:ℝ) = Site.upper dual a b := by
  cases dual <;> simp [upper,Site.upper,massAt]

structure Plan (G : Layout) (k m : ℕ) where
  model : Factor k m
  dual : Bool
  a : ℕ
  b : ℕ
  left : List (Part G k m)
  right : List (Part G k m)

variable {G : Layout} {k m : ℕ}

def accept (g : Geometry) (X : Quilt.Boxes G) (η : ℚ) (P : Plan G k m) :=
  let F := P.model
  decide (0 < F.bound) && F.okay g && F.radius g &&
    walk F X P.dual (start g F P.dual (lower P.dual P.a P.b)) η 0 P.left &&
    walk F X P.dual (start g F P.dual (upper P.dual P.a P.b)) η 0 P.right

theorem amount (η : ℚ) :
    384*tick + 512*tolerance + (η:ℝ) ≤ (marginQ η:ℝ) := by
  norm_num [tick,unit,tolerance,marginQ]
  linarith

theorem accept_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    (r : Quilt.ready (Quilt.sheet G w n)) {P : Plan G k m} {η : ℚ}
    (h : accept (data w) (Quilt.sheet G w n) η P) :
    w.Check P.a P.b η := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,he⟩,hr⟩,hl⟩,hh⟩ := h
  have u := good_model w P.model he
  have a := walk_valid hw ht hn r hb hl
  have b := walk_valid hw ht hn r hb hh
  rw [lower_eq] at a
  rw [upper_eq] at b
  apply Site.Certificate.check (F := split w P.model) (dual := P.dual)
    (δ := tick) (ε := tolerance) (R := price P.model.bound)
    (L := rowBound w P.model) (margin := (marginQ η:ℝ))
  exact ⟨hw,rfl,fun i j => congrArg real (symm w i j),tick_pos.le,near w,
    by norm_num [tolerance],u.2,u.1,good_radius w P.model hr,a,b,amount η⟩

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartMidInspect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc MidCalc.Aggregate Chart.Lattice

namespace Whole

variable {k m : ℕ} {G : Layout}

def walk (F : Factor k m) (X : Quilt.Boxes G) (dual : Bool) (J : Reference) (η : ℚ) :
    ℤ → List (Part G k m) → Bool
  | r, [] => decide (F.bound ≤ r)
  | r, P::ps => decide (P.a-P.d ≤ r) && inspect F X dual J η P &&
    walk F X dual J η (P.a+P.d) ps

theorem inside {x : ℝ} {r a d : ℤ} (h : a-d ≤ r) (e : price r ≤ x)
    (t : x ≤ price (a+d)) : (x-price a)^2 ≤ (price d)^2 := by
  have j := (price_mono h).trans e
  rw [price_add] at t
  rw [sub_eq_add_neg,price_add,price_neg] at j
  nlinarith only [mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr t)]

theorem walk_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    (r : Quilt.ready (Quilt.sheet G w n)) {F : Factor k m}
    {dual : Bool} {t η : ℚ} {ps : List (Part G k m)} {u : ℤ}
    (h : walk F (Quilt.sheet G w n) dual (start (data w) F dual t) η u ps)
    (x : ℝ) (hl : price u ≤ x) (hh : x ≤ price F.bound)
    (z : x = price F.bound → u < F.bound) :
    ∃ a d, (x-a)^2 ≤ d^2 ∧ success (split w F) w dual t (marginQ η) a d := by
  induction ps generalizing u with
  | nil =>
    rw [walk] at h
    have e := of_decide_eq_true h
    exact ((not_lt_of_ge e) (z (le_antisymm hh ((price_mono e).trans hl)))).elim
  | cons P ps ih =>
    rw [walk,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt x (price (P.a+P.d)) with he|he
    · exact ⟨_,_,inside h.1.1 hl he,inspect_ok hw ht hn r h.1.2⟩
    · apply ih h.2 he.le
      intro _
      by_contra! hbad
      exact (not_lt_of_ge (hh.trans (price_mono hbad))) he

theorem walk_valid {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    (r : Quilt.ready (Quilt.sheet G w n)) {F : Factor k m}
    {dual : Bool} {t η : ℚ} {ps : List (Part G k m)}
    (hb : 0 < F.bound)
    (h : walk F (Quilt.sheet G w n) dual (start (data w) F dual t) η 0 ps) :
    Sweeps w (split w F) dual t (price F.bound) (marginQ η) := by
  intro x hx
  obtain ⟨a,d,p,δ,Y,B,Q,hδ,v,c,e⟩ := walk_ok hw ht hn r h x
    (by simpa only [price_zero] using hx.1) hx.2 (fun _ => hb)
  exact ⟨a,d,δ,Y,B,Q,p,hδ,v,c,e⟩

end Whole

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

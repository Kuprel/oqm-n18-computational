import N18.Radial.MosaicPath

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mosaic

structure Band where
  lo : ℕ
  hi : ℕ
  rows : List Row

def Row.check (z : Band) (m : Bool) (w : Row) :=
  decide (w.a ≤ z.lo ∧ z.hi ≤ w.b ∧ w.mode = m) &&
  path Run.l Run.r (fun u => decide (0 < u.n)) w.r w.l w.runs

def Band.check (m : Bool) (z : Band) :=
  path Row.l Row.r (Row.check z m) 600000000 0 z.rows

def valid (m : Bool) (xs : List Band) :=
  path Band.lo Band.hi (Band.check m)
    (if m then 1000000000000 else 990000000000) (if m then 990000000000 else 0) xs

/-- The input for a leaf is identified by source and index within that source. -/
def Covered (xs : List Band) (m : Bool) (t c : ℝ) :=
  ∃ z ∈ xs, ∃ w ∈ z.rows, w.mode = m ∧
    ∃ u ∈ w.runs, ∃ j < u.n, InCell w u j t c

theorem by_band {m : Bool} {xs : List Band} (h : valid m xs = true) {t c : ℝ}
    (ht : t ∈ Icc (tiltUnit (if m then 990000000000 else 0))
      (tiltUnit (if m then 1000000000000 else 990000000000)))
    (hc : c ∈ Icc (biasUnit 0) (biasUnit 600000000)) :
    Covered xs m t c := by
  unfold valid at h
  obtain ⟨z,hz,hz',ht'⟩ := path_covers tilt_mono h ht
  unfold Band.check at hz'
  obtain ⟨w,hw,hw',hc'⟩ := path_covers bias_mono hz' hc
  simp only [Row.check,Bool.and_eq_true,decide_eq_true_eq] at hw'
  obtain ⟨⟨ha,hb,he⟩,hv⟩ := hw'
  obtain ⟨u,hu,hu',hc''⟩ := path_covers bias_mono hv hc'
  have ht'' : t ∈ Icc (tiltUnit w.a) (tiltUnit w.b) :=
    ⟨(tilt_mono ha).trans ht'.1,ht'.2.trans (tilt_mono hb)⟩
  exact ⟨z,hz,w,hw,he,u,hu,select (of_decide_eq_true hu') ht'' hc''⟩

def model (t : ℝ) : Bool := decide (99/100 ≤ t)

theorem choose {xs : Bool → List Band} (h : ∀ m, valid m (xs m) = true)
    {p t : ℝ} (hp : p ∈ Icc (1/2:ℝ) (53/100)) (ht : t ∈ Icc (0:ℝ) 1) :
    Covered (xs (model t)) (model t) t (2*p-1) := by
  apply by_band (h _)
  · unfold model
    by_cases h : 99/100 ≤ t
    · simp only [decide_eq_true h]
      norm_num [tiltUnit]
      constructor <;> linarith [ht.2]
    · simp only [decide_eq_false h,Bool.false_eq_true,if_false]
      norm_num [tiltUnit]
      constructor <;> linarith [ht.1]
  · norm_num [biasUnit]
    constructor <;> linarith [hp.1,hp.2]

end Mosaic
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartMidPadded

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Cosine
open N18.Radial.MidCalc Real

abbrev Family := Bool → Bool → Power.P

def tables (F : Family) : List Track :=
  tracks (weights (F true false)) (weights (F true true))
    (weights (F false false)) (weights (F false true))

def Good (F : Family) := ∀ s v, allowed (F s v) = true

variable {F : Family}

theorem Good.read (h : Good F) (s v : Bool) :
    (tables F).map (fun a => a.get s v) = weights (F s v) := by
  have e (s v) := weights_length (h s v)
  rw [tables,read_tracks _ _ _ _ (by rw [e,e]) (by rw [e,e]) (by rw [e,e])]
  cases s <;> cases v <;> rfl

theorem Good.near (h : Good F) {x : ℤ} {t : ℝ} (hx : Near x (cos t) 64)
    (s v : Bool) :
    Near ((MidCalc.sample (tables F) x).get s v) (series t 0 (F s v)) 34000 := by
  rw [read_sample,h.read]
  exact weight_error hx (h s v)

theorem Good.range (h : Good F) (t : ℝ) (s v : Bool) :
    |series t 0 (F s v)| ≤ 4 := by
  have hs : (size (F s v):ℝ) ≤ 4 := by exact_mod_cast (of_decide_eq_true (h s v)).2.1
  exact (series_bound _ _ _).trans hs

def field (F : Family) (s : Bool) (t z : ℝ) :=
  series t 0 (F s false) + z*series t 0 (F s true)

def eval (q : Track) (s : Bool) (z : ℤ) :=
  q.get s false + product z (q.get s true)

theorem Good.field_error (h : Good F) {x z : ℤ} {t u : ℝ}
    (hx : Near x (cos t) 64) (hz : Near z u 16) (hu : |u| ≤ 1)
    (s : Bool) :
    Near (eval (MidCalc.sample (tables F) x) s z) (field F s t u) 69000 := by
  have p := h.near hx s false
  have q := h.near hx s true
  have b := q.bound (h.range t s true) (N:=5) (by norm_num [tick,unit])
  exact (p.add (hz.mul q hu b)).mono (by norm_num)

end Cosine

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

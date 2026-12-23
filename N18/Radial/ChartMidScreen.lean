import N18.Radial.ChartMidBridge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

namespace Cosine

def ray (F : Family) (j : ℕ) := MidCalc.sample (tables F) (beam j)

def screenI (T : ℕ → Track) (s : Bool) (a b : ℤ) (j n : ℕ) :=
  let l := (circular a).sin
  let r := (circular b).sin
  Span.scan (fun i =>
    let q := T i
    (Span.pt (eval q s l)).join (Span.pt (eval q s r))) j n

def band (T : ℕ → Track) (s : Bool) (a b : ℤ) (j n : ℕ) :=
  ((screenI T s a b j n).pad 69000).pad buffer

variable {T : ℕ → Track} {F : Family} {s : Bool} {j n i : ℕ} {a b : ℤ} {z u v t : ℝ}

theorem edge (h : Good F) (hT : ∀ k ≤ 4096, T k = ray F k) (h₀ : j ≤ i)
    (h₁ : i ≤ j+n) (hn : j+n ≤ 4096)
    (ha : Near (circular a).sin u 16) (hb : Near (circular b).sin v 16)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hz : z ∈ Icc u v) :
    ((screenI T s a b j n).pad 69000).Holds (field F s (aim i) z) := by
  have p := (beam_near (h₁.trans hn)).mono (show (4:ℝ) ≤ 64 by norm_num)
  have x := h.field_error p ha hu s
  have y := h.field_error p hb hv s
  have q : T i = MidCalc.sample (tables F) (beam i) := hT i (h₁.trans hn)
  rw [← q] at x y
  have l : (screenI T s a b j n).Holds (real (eval (T i) s (circular a).sin)) :=
    Span.scanned h₀ h₁ ((Span.point _).left _)
  have r : (screenI T s a b j n).Holds (real (eval (T i) s (circular b).sin)) :=
    Span.scanned h₀ h₁ ((Span.point _).right _)
  obtain ⟨c,hc,rfl⟩ := Series.exists_blend hz
  rw [show field F s (aim i) (blend c u v) =
    blend c (field F s (aim i) u) (field F s (aim i) v) by unfold field blend; ring]
  exact keeps (l.pad (by simpa only [Near,tick,mul_one_div,real,Int.cast_ofNat] using x))
    (r.pad (by simpa only [Near,tick,mul_one_div,real,Int.cast_ofNat] using y)) hc

theorem enclose (h : Good F) (hT : ∀ k ≤ 4096, T k = ray F k)
    (hn : j+n ≤ 4096) (hp : 0 < n) (ht : t ∈ Icc (aim j) (aim (j+n)))
    (ha : Near (circular a).sin u 16) (hb : Near (circular b).sin v 16)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hz : z ∈ Icc u v) :
    (band T s a b j n).Holds (field F s t z) :=
  field_between h (abs_le.mpr ⟨(abs_le.mp hu).1.trans hz.1,hz.2.trans (abs_le.mp hv).2⟩)
    ht hp (fun _ hi hk => edge h hT hi hk hn ha hb hu hv hz)

end Cosine

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

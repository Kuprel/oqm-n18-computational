import N18.Majority.Southern

/-! # The price on the selected northern set is covered by its physical demand -/
noncomputable section
namespace N18.Majority
open Real
open Harmonic (Dir Mix)

def offered (g : Spec) (v : Quote) (x θ : ℝ) :=
  atHeight (windowsN g) northY x fun p => evalMark v p (cos θ)

theorem offered_limited {α : Type} {g : Spec} {b : Budget} (a : Routes b g) (v : Quote)
    (x θ : α → ℝ) : Limited fun y => offered g v (x y) (θ y) := by
  unfold offered atHeight
  refine Limited.list _ _ fun p hp => ?_
  exact ((a.north.window hp).limited.pre x).mul (((mark_planar v).limited p.point.h).pre θ)

namespace Observation
variable {m n : ℕ} {a : Design m n} {c s t u : ℝ} {o : Corridor a c s}
  (w : Observation o t u) {f : Selection}

def tariff (x θ : ℝ) :=
  let point (s : String) (d : Dir) := offered a.g (Fence.prices s.toUTF8 d) x θ
  o.mix.u.avg (w.tilt.u.avg (point o.feesL w.tilt.p) (point o.feesL w.tilt.q))
    (w.tilt.u.avg (point o.feesR w.tilt.p) (point o.feesR w.tilt.q))

theorem tariff_limited {α : Type} (x θ : α → ℝ) :
    Limited fun y => w.tariff (x y) (θ y) := by
  have H (p : Quote) := offered_limited a.routes p x θ
  exact Limited.avg _ (Limited.avg _ (H _) (H _)) (Limited.avg _ (H _) (H _))

theorem tariff_le {x : ℝ} (h : 0 ≤ x) (k : x < 1) (θ : ℝ) :
    w.tariff x θ ≤ latitude false c s t u x θ := by
  obtain ⟨j,hl,hr,he⟩ := mark_at_height a.routes h k
  have R := o.close
  simp only [adjoining,Harmonic.biasPair,decide_eq_true_eq,Bool.and_eq_true] at R
  have B : o.l.law.bias ≤ o.r.law.bias := R.1.1.1.le
  have D := Fence.protects_ok o.mix w.tilt B (w.tilt.pair.test a.routes.path)
    w.t0 w.u0 w.tu o.hedge hl hr (radius_pos x) (radius_unit h k.le) (abs_cos_le_one θ)
  simp only [tariff,offered,he]
  exact D

variable [NeZero m]

def tab (f : Selection) :=
  o.mix.u.avg (w.tilt.u.avg (a.price o.feesL w.tilt.p f) (a.price o.feesL w.tilt.q f))
    (w.tilt.u.avg (a.price o.feesR w.tilt.p f) (a.price o.feesR w.tilt.q f))

theorem tab_eq (hf : f.Ok) :
    w.tab f = height (fun x => longitude (fun θ => w.tariff x θ * complement f.north x θ)) := by
  simp only [tab,Design.price,a.exact_price hf,tariff,offered,← Mix.mul,Mean.avg]

theorem tab_lower (hf : f.Ok) : w.tab f ≤ northMass c s t u (complement f.north) := by
  have k := hf.north.complement
  rw [w.tab_eq hf,northMass]
  refine height_mono_on ?_ (north_bounded k c s t u) ?_
  · apply Limited.expect
    exact (w.tariff_limited _ _).mul (Limited.range fun _ => k.range _ _)
  · intro x hx h
    refine longitude.mono ((w.tariff_limited (fun _ => x) id).mul (k.range x).limited)
      ((Limited.lat_angle false c s t u x).mul (k.range x).limited) ?_
    exact fun θ => mul_le_mul_of_nonneg_right (w.tariff_le hx h θ) (k.range x θ).1

#print axioms tab_lower
end Observation
end N18.Majority

import N18.Radial.FoldAxis

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


theorem sign_reverse {x : ℝ} (hx : x ≠ 0) :
    sign (bit (-x)) = -sign (bit x) := by
  rcases lt_or_gt_of_ne hx with h|h
  · simp [bit,sign,h.not_ge,h.le]
  · simp [bit,sign,h.le,h.not_ge]

theorem neg_roots (x : ℝ) : roots (-x) = -roots x := by
  unfold roots
  ring

structure Profile where
  shape : Shape
  law : shape.Transform uniform axis
  odd : OddFields shape

def makeProfile {d : Data} {m : ℕ} (ht : d.transforms = true)
    (hf : (d.checkSigns m && d.parity) = true) : Profile :=
  let hh : d.checkSigns m = true ∧ d.parity = true := by simpa only [Bool.and_eq_true] using hf
  let h := Data.signs hh.1
  ⟨d.model h,d.verified h ht,Data.odd_fields h hh.2⟩

theorem cap_moment (P : Profile) (w v : Direction) :
    (∫ R, P.shape.first w (capAxis R)*sign (hemisphere capAxis v R) +
        P.shape.second w (capAxis R)*sign (rings capAxis v R) ∂uniform) = dot w v/2 := by
  rw [← P.law.moment obs linear w v]
  apply integral_congr_ae
  filter_upwards [no_ties v] with R h
  by_cases hz : 0 ≤ zed R
  · simp only [hemisphere,rings,capAxis,if_pos hz]
  · simp only [hemisphere,rings,capAxis,if_neg hz,P.odd.first,P.odd.second,dot_neg,
      neg_roots,sign_reverse h.1,sign_reverse h.2,neg_mul_neg]

def preparation (p : Direction → Profile) : Pure (both uniform) (rule capAxis) :=
  channels capAxis (fun u => (p u).shape) cap_obs.simple_rule cap_obs.ring_rule
    (fun u => (p u).law.smooth.int_first cap_obs)
    (fun u => (p u).law.smooth.int_second cap_obs)
    (fun u => cap_moment (p u))

end
end N18.Interpolation.LabelLaw.Ball

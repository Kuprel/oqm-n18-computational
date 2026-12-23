import N18.Radial.ChartMidMeridianBrisk
import N18.Radial.ChartMidMeridianCratePack
import N18.Radial.ChartFirstInlandQuotesProof

namespace N18.Radial.TinyNative.Delta.Meridian.Brisk
open Shifted Quick Fast
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos upDiv_ge)

set_option maxRecDepth 8192
set_option maxHeartbeats 180000

theorem panels_eq (F : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (s : Fence) :
    panels F g r pair s = Sail.panels F g r pair s := by
  simp only [panels,Sail.panels,Quotes.toll_eq]

theorem build_eq (D : Key → Node) (g : Base) (r : Rates) (ss : List Fence) (ts : List Track) :
    build D g r ss ts = Sail.build D g r ss ts := by
  simp only [build,Sail.build,funext (panels_eq _ _ _ _)]

theorem threshold (f : Meter.Fee) {l : ℤ}
    (h : (if f.slope ≤ 0 then f.rent else max f.rent (upDiv (f.hi*f.slope) radix)) ≤ l) :
    f.rent ≤ l ∧ (f.slope ≤ 0 ∨ f.hi*f.slope ≤ l*radix) := by
  split at h
  · next he => exact ⟨h,Or.inl he⟩
  have ⟨ha,hb⟩ := max_le_iff.mp h
  exact ⟨ha,Or.inr ((upDiv_ge _ radix_pos).trans (mul_le_mul_of_nonneg_right hb radix_pos.le))⟩

theorem safe (p : Meter.Grid) (b : Meter.Bucket) (q : Hint)
    (h : prepare b = some q) (i : q.threshold ≤ ((Coupon.ready p).bounds.get q.a).lo)
    (j : q.threshold ≤ ((Coupon.ready p).bounds.get q.b).lo) :
    Coupon.width (Coupon.ready p) b = q.amount := by
  rw [Coupon.width_eq,Meter.bucketWidth]
  unfold prepare at h
  dsimp only at h
  split at h
  · next a d hc =>
    split at h
    · next ok =>
      obtain ⟨hx,lx,ha,hb,hi,hj⟩ := ok
      have e := Option.some.inj h
      subst q
      simp only [Coupon.ready,get_ofFn] at i j
      have ⟨hr,hs⟩ := threshold b.cut (le_min i j)
      exact Coupon.full b.cut (Coupon.due_ge p b.price hc hx lx ha hb hi hj) hr hs
    cases h
  cases h

theorem size_eq (p : Meter.Grid) (z : Slip) :
    size (Coupon.ready p) z = Coupon.width (Coupon.ready p) z.b := by
  unfold size
  rw [z.correct]
  split
  · rfl
  next q e =>
    split
    · next h => exact (safe p z.b q e h.1 h.2).symm
    rfl

end N18.Radial.TinyNative.Delta.Meridian.Brisk

import N18.Harmonic.SmallCuts
import N18.Harmonic.Equator
/-!
# All cuts on the folded hemisphere
-/
noncomputable section
namespace N18.Harmonic
open Radial

variable {m : Bool} {l r : Law} {p c s t h δ : ℝ} {g : Grid} {u : Direction} {v v' : String}

theorem equator_ok (he : equator g v = true) (w : Through (extended g.tilt) t h)
    {i : Ix} (hi : reserve i = 0) : interpolated v w i = 0 := by
  have aux (d : Dir) (hd : d ∈ extended g.tilt) : priceAt v d i = 0 := by
    have a := indices_all (List.all_eq_true.mp he d hd) i
    simp only [hi,bne_self_eq_false,Bool.false_or,beq_iff_eq] at a
    simp only [priceAt,mark,a,Int.cast_zero,zero_div]
  rw [interpolated,Mix.vec,aux _ w.pair.mem.1,aux _ w.pair.mem.2,w.u.same]

theorem mixed_fold (d : Between l r c s) (x y : Vec) :
    hits (d.u.law l.full r.full) x y = d.fold x y := by
  rw [hits,Between.fold,inside,inside,d.u.add]
  exact congrArg₂ (· + ·) (d.u.joint (l.full false) (r.full false) x x)
    (d.u.joint (l.full true) (r.full true) x y)

theorem small_fold (hp : 1/2 < p) (hq : p < 1)
    (d : Between l r (bias p) (scale p)) (a : Axis u)
    (hg : Checked m g) (hl : Law.check m l = true) (hr : Law.check m r = true)
    (hc : l.C ≤ bias p) (hd : 0 < δ)
    (hL : ∀ k ∈ extended g.tilt, coversSmall g l δ k (priceAt v k))
    (hR : ∀ k ∈ extended g.tilt, coversSmall g r δ k (priceAt v' k))
    (he : equator g v = true) (he' : equator g v' = true)
    (hk : Shield.protect m l r g v v' = true)
    {S T : Set E} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hb : pairing rho (a.A.take m S) ≤ δ) :
    d.fold (a.A.take m S) (a.A.take m T) ≤ CutCost p u S T := by
  obtain ⟨w⟩ := tilt_spans hg.track (abs_nonneg u.z) a.pos a.unit
  have hf (j : Bool) : Transfer a m p j g (d.fee w j) :=
    transfer hg (fee_controls hg hl hr d w j)
  let V := d.u.vec (interpolated v w) (interpolated v' w)
  let A := d.u.law l.full r.full
  have hV : Flat V := (price_flat v w).mix (price_flat v' w) d.u
  have hA (j : Bool) (i : Ix) : Flat (A j i) := (flat_row l j i).mix (flat_row r j i) d.u
  have hI : Invoices g δ A V (d.fee w) :=
    (interpolated_ok w hL).mix (interpolated_ok w hR) d.u
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Shield.protect_ok hg d w hc (abs_nonneg u.z) a.pos a.unit hk
  have hP : Shield.Protected m (bias p) (scale p) |u.z| a.h V :=
    (h₁.mix h₂ w.u).mix (h₃.mix h₄ w.u) d.u
  rw [← mixed_fold]
  refine sum_invoices hd (a.A.take_nn m S) hb ?_ (cut_floor a hp hV hP hs T)
    (invoice_row hp hq hA hV hf hI hs ht)
  intro i hi
  have hz : ∀ j k, A j i k = 0 := by
    intro j k
    simp only [A,Mix.law,Mix.vec,law_empty hl hi,law_empty hr hi,d.u.same]
  constructor
  · change rowHit A _ _ i = 0
    simp [rowHit,pairing,hz]
  · simp only [V,Mix.vec,equator_ok he w hi,equator_ok he' w hi,d.u.same]

#print axioms small_fold
end N18.Harmonic

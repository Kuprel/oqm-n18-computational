import N18.Harmonic.Unfold
/-!
# One fixed law satisfying every measurable cut
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory

def jointCut (f : Bool → JointDensity) (S T : Set E) :=
  rectangle S S (f false) + rectangle S T (f true)

structure Candidate (p : ℝ) where
  kernel : Bool → JointDensity
  integrable : ∀ j, Integrable (kernel j)
  positive : ∀ j z, 0 ≤ kernel j z
  unit : jointCut kernel Set.univ Set.univ = 1
  cut : ∀ u S T, MeasurableSet S → MeasurableSet T → jointCut kernel S T ≤ CutCost p u S T

variable {p c s : ℝ} {m : Bool} {l r : Law} {g G : Grid} {v v' : String} {δ : ℝ}

def Between.kernel (d : Between l r c s) (m j : Bool) (z : E × E) :=
  d.u.avg (l.kernel m j z) (r.kernel m j z)

theorem Between.pos (d : Between l r c s) (m j : Bool) (z : E × E) :
    0 ≤ d.kernel m j z := d.u.lower (l.kernel_nn ..) (r.kernel_nn ..)

theorem Between.integrable (d : Between l r c s) (m j : Bool) : Integrable (d.kernel m j) :=
  ((l.kernel_int m j).const_mul d.u.a).add ((r.kernel_int m j).const_mul d.u.b)

theorem Between.mass (d : Between l r c s) (m : Bool) {S T : Set E}
    (hs : MeasurableSet S) (ht : MeasurableSet T) :
    jointCut (d.kernel m) S T = d.both m S T := by
  have e (j : Bool) (R : Set E) (hR : MeasurableSet R) :
      rectangle S R (d.kernel m j) =
      d.u.avg (rectangle S R (l.kernel m j)) (rectangle S R (r.kernel m j)) := by
    unfold kernel Mix.avg
    rw [rectangle_add hs hR ((l.kernel_int m j).const_mul d.u.a)
      ((r.kernel_int m j).const_mul d.u.b),rectangle_mul,rectangle_mul]
  rw [jointCut,e _ _ hs,e _ _ ht,both,Law.both,Law.both,d.u.add]

theorem Law.normal (hl : Law.check m l = true) (A : Az)
    (hm : Agree (A.take m Set.univ) base) : l.both m Set.univ Set.univ = 1 := by
  have e : A.image Set.univ = Set.univ := Set.preimage_univ
  rw [l.on_invariant m A MeasurableSet.univ MeasurableSet.univ e e,inside_agree hm hm]
  exact law_mass hl

theorem Between.normal (d : Between l r (bias p) (scale p))
    (hg : Checked m g) (hl : Law.check m l = true) (hr : Law.check m r = true) :
    jointCut (d.kernel m) Set.univ Set.univ = 1 := by
  obtain ⟨a⟩ := axis_exists pole
  obtain ⟨w⟩ := tilt_spans hg.track (abs_nonneg pole.z) a.pos a.unit
  have hf : Transfer a m p false g (d.fee w false) :=
    transfer hg (fee_controls hg hl hr d w false)
  have hm := mean_agree hg hf
  rw [d.mass m MeasurableSet.univ MeasurableSet.univ,both,Law.normal hl a.A hm,
    Law.normal hr a.A hm,d.u.same]

structure Vertex (m : Bool) (g G : Grid) (δ : ℝ) (l : Law) (v : String) : Prop where
  law : Law.check m l = true
  zero : equator g v = true
  small : ∀ k ∈ extended g.tilt, coversSmall g l δ k (priceAt v k)
  large : ∀ k ∈ extended G.tilt, coversLarge G l δ k

theorem candidate_of (hp : 1/2 < p) (hq : p < 1)
    (hg : Checked m g) (hG : Checked m G)
    (hl : Vertex m g G δ l v) (hr : Vertex m g G δ r v')
    (hb : biasPair l r = true) (hk : Shield.protect m l r g v v' = true)
    (hd : 0 < δ) (hc : l.C ≤ bias p) (hc' : bias p ≤ r.C) :
    Nonempty (Candidate p) := by
  have hs : 0 ≤ scale p := by unfold scale;positivity
  have e : bias p^2+scale p^2=1 := by rw [scale_sq hp hq];ring
  obtain ⟨d⟩ := between_laws hl.law hr.law hb hc hc' hs e
  refine ⟨⟨d.kernel m,d.integrable m,d.pos m,d.normal hg hl.law hr.law,?_⟩⟩
  intro u S T hS hT
  obtain ⟨a⟩ := axis_exists u
  rw [d.mass m hS hT]
  refine d.unfold_cut a m ?_ hS hT
  intro X Y hx hy
  rcases le_total (pairing rho (a.A.take m X)) δ with h|h
  · exact small_fold hp hq d a hg hl.law hr.law hc hd hl.small hr.small hl.zero hr.zero hk hx hy h
  · exact large_fold hp hq d a hG hl.law hr.law hl.large hr.large hx hy h

#print axioms candidate_of
end N18.Harmonic

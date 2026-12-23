import N18.Harmonic.Reflected
/-!
# From symmetric cuts to arbitrary cuts

The union and intersection of a cut with its reflection are
separately invariant. Their combined demand is unchanged, while
their combined pair mass can only increase.
-/
noncomputable section
namespace N18.Harmonic
open Radial MeasureTheory

variable {S S' T T' : Set E} {f : JointDensity}

theorem partition_cost {f : E → ℝ} (hf : Integrable f)
    (h : MeasurableSet S) (h' : MeasurableSet S') :
    portion (S ∪ S') f + portion (S ∩ S') f = portion S f + portion S' f := by
  unfold portion
  rw [← avg_add (hf.indicator (h.union h')) (hf.indicator (h.inter h')),
    ← avg_add (hf.indicator h) (hf.indicator h')]
  congr 1
  ext x
  by_cases hx : x ∈ S <;> by_cases hy : x ∈ S' <;> simp [hx,hy]

theorem cost_union_inter (p : ℝ) (u : Direction) (hs : MeasurableSet S)
    (hs' : MeasurableSet S') (ht : MeasurableSet T) (ht' : MeasurableSet T') :
    CutCost p u (S ∪ S') (T ∪ T') + CutCost p u (S ∩ S') (T ∩ T') =
      CutCost p u S T + CutCost p u S' T' := by
  unfold CutCost
  rw [add_add_add_comm,partition_cost (need_int ..) hs hs',
    partition_cost (need_int ..) ht ht',add_add_add_comm]

theorem rectangles (hf : Integrable f) (hn : ∀ z, 0 ≤ f z)
    (hs : MeasurableSet S) (hs' : MeasurableSet S') (ht : MeasurableSet T) (ht' : MeasurableSet T') :
    rectangle S T f + rectangle S' T' f ≤
    rectangle (S ∪ S') (T ∪ T') f + rectangle (S ∩ S') (T ∩ T') f := by
  unfold rectangle
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have i := hf.indicator (hs.prod ht)
  have i' := hf.indicator (hs'.prod ht')
  have j := hf.indicator ((hs.union hs').prod (ht.union ht'))
  have j' := hf.indicator ((hs.inter hs').prod (ht.inter ht'))
  rw [← integral_add i i',← integral_add j j']
  apply integral_mono (i.add i') (j.add j')
  rintro ⟨x,y⟩
  by_cases hx : x ∈ S <;> by_cases hx' : x ∈ S' <;>
    by_cases hy : y ∈ T <;> by_cases hy' : y ∈ T' <;> simp [hx,hx',hy,hy',hn]

def Law.both (l : Law) (m : Bool) (S T : Set E) :=
  rectangle S S (l.kernel m false) + rectangle S T (l.kernel m true)

theorem Law.super (l : Law) (m : Bool) (A : Az) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    l.both m S T + l.both m S T ≤
    l.both m (S ∪ A.image S) (T ∪ A.image T) + l.both m (S ∩ A.image S) (T ∩ A.image T) := by
  have a := rectangles (l.kernel_int m false) (l.kernel_nn _ _) hs (A.image_meas hs)
    hs (A.image_meas hs)
  have b := rectangles (l.kernel_int m true) (l.kernel_nn _ _) hs (A.image_meas hs)
    ht (A.image_meas ht)
  rw [l.image_eq] at a b
  unfold both
  linarith only [a,b]

theorem Law.on_invariant (l : Law) (m : Bool) (A : Az) (hs : MeasurableSet S)
    (ht : MeasurableSet T) (e : A.image S = S) (e' : A.image T = T) :
    l.both m S T = inside l (A.take m S) (A.take m T) := by
  rw [both,l.symmetric m false A hs hs e,l.symmetric m true A hs ht e']
  rfl

variable {l r : Law} {p c s : ℝ} {u : Direction}

def Between.both (d : Between l r c s) (m : Bool) (S T : Set E) :=
  d.u.avg (l.both m S T) (r.both m S T)

theorem Between.unfold_cut (d : Between l r c s) (a : Axis u) (m : Bool)
    (bound : ∀ S T, MeasurableSet S → MeasurableSet T →
      d.fold (a.A.take m S) (a.A.take m T) ≤ CutCost p u S T)
    (hs : MeasurableSet S) (ht : MeasurableSet T) : d.both m S T ≤ CutCost p u S T := by
  have symmetric (U V : Set E) (hu : MeasurableSet U) (hv : MeasurableSet V)
      (e : a.A.image U = U) (e' : a.A.image V = V) : d.both m U V ≤ CutCost p u U V := by
    rw [both,l.on_invariant m a.A hu hv e e',r.on_invariant m a.A hu hv e e']
    exact bound _ _ hu hv
  have hs' := a.A.image_meas hs
  have ht' := a.A.image_meas ht
  have bu := symmetric _ _ (hs.union hs') (ht.union ht') (a.A.image_union S) (a.A.image_union T)
  have bi := symmetric _ _ (hs.inter hs') (ht.inter ht') (a.A.image_inter S) (a.A.image_inter T)
  have e := add_le_add bu bi
  rw [cost_union_inter p u hs hs' ht ht',a.image_cost] at e
  have ex := d.u.mono (l.super m a.A hs ht) (r.super m a.A hs ht)
  rw [d.u.add,d.u.add] at ex
  unfold both at e ⊢
  linarith only [e,ex]

#print axioms Between.unfold_cut
end N18.Harmonic

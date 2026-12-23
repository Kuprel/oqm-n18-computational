import N18.Harmonic.Corners

/-! # Large cuts on the folded hemisphere -/
noncomputable section
namespace N18.Harmonic
open Radial

def inside (l : Law) (x y : Vec) := joint (l.full false) x x + joint (l.full true) x y

def excess (l : Law) (x y : Vec) :=
  Pair.outside (l.full false) base base x x + Pair.outside (l.full true) base base x y

variable {m : Bool} {l r : Law} {p c s t h δ : ℝ} {g : Grid} {u : Direction}

def Between.fold (d : Between l r c s) (x y : Vec) := d.u.avg (inside l x y) (inside r x y)

theorem inside_agree {x y a b : Vec} (hx : Agree x a) (hy : Agree y b) (l : Law) :
    inside l x y = inside l a b := by rw [inside,inside,hx.law hx,hx.law hy]

theorem excess_inside (hl : Law.check m l = true) (x y : Vec) :
    excess l x y = 1-inside l (base-x) (base-y) := by
  rw [excess,outside_inside,outside_inside,inside]
  linarith only [law_mass hl]

theorem payment_avg (g : Grid) (u : Mix) (P Q x : Fractions) :
    payment g (fun p r => u.avg (P p r) (Q p r)) x =
      u.avg (payment g P x) (payment g Q x) := by
  unfold payment
  simp only [Mix.avg,add_mul,mul_assoc,expect_add,expect_mul]

theorem payments (g : Grid) (u : Mix) (P Q : Bool → Fractions) (x y : Fractions) :
    payment g (fun p r => u.avg (P false p r) (Q false p r)) x +
    payment g (fun p r => u.avg (P true p r) (Q true p r)) y =
    u.avg (payment g (P false) x + payment g (P true) y)
      (payment g (Q false) x + payment g (Q true) y) := by
  rw [payment_avg,payment_avg,u.add]

theorem bounds_mixed (d : Between l r c s) (w : Through (extended g.tilt) t h)
    (hL : ∀ k ∈ extended g.tilt, coversLarge g l δ k)
    (hR : ∀ k ∈ extended g.tilt, coversLarge g r δ k)
    {x y : Fractions} (hx : Good g x) (hy : Good g y) (hb : pairing rho (moment g x) ≤ 1-δ) :
    payment g (d.fee w false) x + payment g (d.fee w true) y ≤
      d.u.avg (excess l (moment g x) (moment g y)) (excess r (moment g x) (moment g y)) := by
  have step (L : Law) (hC : ∀ k ∈ extended g.tilt, coversLarge g L δ k) :
      payment g (fun p r => w.u.avg (Due false L w.p p r) (Due false L w.q p r)) x +
      payment g (fun p r => w.u.avg (Due true L w.p p r) (Due true L w.q p r)) y ≤
      excess L (moment g x) (moment g y) := by
    rw [payments g w.u (fun j => Due j L w.p) (fun j => Due j L w.q)]
    exact w.u.upper (hC _ w.pair.mem.1 _ _ hx hy hb) (hC _ w.pair.mem.2 _ _ hx hy hb)
  unfold Between.fee
  rw [payment_avg g d.u,payment_avg g d.u,← d.u.add]
  exact d.u.mono (step l hL) (step r hR)

def CutCost (p : ℝ) (u : Direction) (S T : Set E) :=
  portion S (need p u false)+portion T (need p u true)

theorem cut_total (hp : 1/2 < p) (hq : p < 1) (u : Direction)
    {S T : Set E} (hs : MeasurableSet S) (ht : MeasurableSet T) :
    CutCost p u S T + CutCost p u Sᶜ Tᶜ = 1 := by
  rw [CutCost,CutCost,add_add_add_comm,portion_compl hs (need_int ..),
    portion_compl ht (need_int ..),need_unit hp hq]

theorem take_diff (A : Az) (m : Bool) {S : Set E} (hs : MeasurableSet S)
    (e : Agree (A.take m Set.univ) base) {v : Vec} (hv : Agree v (A.take m Sᶜ)) :
    Agree (base-v) (A.take m S) := by
  have h := e.symm.sub hv
  rwa [← A.take_compl m hs,add_sub_cancel_right] at h

theorem large_fold (hp : 1/2 < p) (hq : p < 1)
    (d : Between l r (bias p) (scale p)) (a : Axis u)
    (hg : Checked m g) (hl : Law.check m l = true) (hr : Law.check m r = true)
    (hL : ∀ k ∈ extended g.tilt, coversLarge g l δ k)
    (hR : ∀ k ∈ extended g.tilt, coversLarge g r δ k)
    {S T : Set E} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hb : δ ≤ pairing rho (a.A.take m S)) :
    d.fold (a.A.take m S) (a.A.take m T) ≤ CutCost p u S T := by
  obtain ⟨w⟩ := tilt_spans hg.track (abs_nonneg u.z) a.pos a.unit
  have hf (j : Bool) : Transfer a m p j g (d.fee w j) :=
    transfer hg (fee_controls hg hl hr d w j)
  obtain ⟨x,hx,ex,bx⟩ := simultaneous hp hg (hf false) hs.compl
  obtain ⟨y,hy,ey,by'⟩ := simultaneous hp hg (hf true) ht.compl
  have hmean := mean_agree hg (hf false)
  have h₁ := take_diff a.A m hs hmean ex
  have h₂ := take_diff a.A m ht hmean ey
  have hb' : pairing rho (moment g x) ≤ 1-δ := by
    have e := h₁ rho flat_rho
    have aux : pairing rho (base-moment g x) = pairing rho base-pairing rho (moment g x) := by
      simp only [pairing,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [aux,base_unit] at e
    linarith only [e,hb]
  have e := (add_le_add bx by').trans (bounds_mixed d w hL hR hx hy hb')
  rw [excess_inside hl,excess_inside hr,inside_agree h₁ h₂,inside_agree h₁ h₂,
    d.u.sub,d.u.same] at e
  change CutCost p u Sᶜ Tᶜ ≤ 1-d.fold (a.A.take m S) (a.A.take m T) at e
  linarith only [cut_total hp hq u hs ht,e]

#print axioms large_fold
end N18.Harmonic

import N18.Radial.ChartMidQuadratures

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → V n} {g : Ω → ℝ}

def signedPoint (dual : Bool) (p : V (n+1)) := if dual then -p else p

def Quad.orient (P : Quad (n+1)) (dual : Bool) (z : V n) : Quad (n+1) :=
  if dual then ⟨P.K,head 0 z - P.b,P.c+1⟩ else P

theorem Quad.orient_value (P : Quad (n+1)) (dual : Bool) (z : V n) (p : V (n+1)) :
    (P.orient dual z).value p = P.value (signedPoint dual p) +
      if dual then inner (tail p) z + 1 else 0 := by
  cases dual
  · simp [orient,signedPoint]
  · have h : cross P.K (-p) (-p) = cross P.K p p := by
      simp [cross,act,inner]
    have e : inner (-p) P.b = -inner p P.b := by simp [inner]
    simp only [orient,value,signedPoint,if_true,h,e,dot_sub,head_dot]
    ring

theorem signed_zero (dual : Bool) (B : Rect n (k+1)) (u : V k) :
    signedPoint dual (act (augment dual B) (head 1 u)) 0 = -1 := by
  cases dual <;> simp [signedPoint,act,augment,inner,Fin.sum_univ_succ,head]

theorem hinge_flip (hf : Finite μ f) (hg : Integrable g μ)
    (mass : (∫ x, g x ∂μ) = 1) (z : V n) (hz : vecInt μ f Set.univ = z)
    (p : V (n+1)) (hp : p 0 = 1) :
    hinge μ (fun x => inner (expanded f g x) p) =
      hinge μ (fun x => inner (expanded f g x) (-p)) + (inner (tail p) z + 1) := by
  let v := fun x => inner (f x) (tail p)
  have hv : Integrable v μ := hf.dot _
  have ht : (∫ x, v x ∂μ) = inner (tail p) z := by
    rw [← hz,inner_comm (tail p),hf.eval,setIntegral_univ]
  have h₁ (x : Ω) : inner (expanded f g x) p = g x + v x := by
    rw [expanded,inner_comm,head_dot,hp,one_mul,inner_comm (tail p)]
  have h₂ (x : Ω) : inner (expanded f g x) (-p) = -(g x + v x) := by
    rw [← h₁]
    simp [inner]
  have e (a : ℝ) : max a 0 = max (-a) 0 + a := by
    rcases le_total a 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),neg_add_cancel]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_add]
  have hi : Integrable (fun x => max (-(g x + v x)) 0) μ :=
    (hg.add hv).neg.sup (integrable_zero _ _ _)
  simp only [hinge,h₁,h₂]
  conv_lhs => arg 2; ext x; rw [e]
  have hgv : Integrable (fun x => g x + v x) μ := hg.add hv
  rw [integral_add hi hgv,integral_add hg hv,mass,ht,add_comm (1:ℝ)]

theorem orient_bound (hf : Finite μ f) (hg : Integrable g μ)
    (mass : (∫ x, g x ∂μ) = 1) (z : V n) (hz : vecInt μ f Set.univ = z)
    (dual : Bool) (p : V (n+1)) (hp : signedPoint dual p 0 = -1) (P : Quad (n+1))
    (h : hinge μ (fun x => inner (expanded f g x) (signedPoint dual p)) ≤
      P.value (signedPoint dual p)) :
    hinge μ (fun x => inner (expanded f g x) p) ≤ (P.orient dual z).value p := by
  rw [Quad.orient_value]
  cases dual
  · simpa only [signedPoint,Bool.false_eq_true,if_false,add_zero] using h
  · have e : p 0 = 1 := by simpa [signedPoint] using hp
    rw [hinge_flip hf hg mass z hz p e]
    exact add_le_add h le_rfl

end Moment
end
end N18.Interpolation.Shells

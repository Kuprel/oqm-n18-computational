import N18.Radial.ChartMidCombine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


variable {k m : ℕ} {w : Site} {F : Moment.Split 88 k m} {dual : Bool}

def points (dual : Bool) (B : Rect 88 (k+1)) : Set (V 89) :=
  {p | ∃ u : V k, normSq u ≤ 1 ∧ p = signedPoint dual (act (augment dual B) (head 1 u))}

theorem priced (hw : w.Valid) {B : Rect 88 (k+1)}
    {R : Bool → Bool → Quad 89}
    (h : ∀ s b, Prices w (points dual B) s b Set.univ (R s b))
    (u : V k) (hu : normSq u ≤ 1) :
    hinge tableLaw (fun x => Shells.inner (expanded vector w.due x)
      (act (augment dual B) (head 1 u))) ≤
    ((Prices.sum4 R).orient dual total).value (act (augment dual B) (head 1 u)) :=
  orient_bound vector_finite (Site.due_int hw) (Site.due_unit hw) total cut_total dual _
    (signed_zero dual B u) _ (Prices.all hw h _ ⟨u,hu,rfl⟩ (signed_zero dual B u))

def Sweeps (w : Site) (F : Moment.Split 88 k m) (dual : Bool) (t R η : ℝ) :=
  ∀ r ∈ Icc (0:ℝ) R, ∃ (a d δ : ℝ) (Y : Rect m (k+1)) (B : Rect 88 (k+1))
      (Q : Bool → Bool → Quad 89),
    (r-a)^2 ≤ d^2 ∧ 0 ≤ δ ∧
    (∀ i j, |F.affine dual total t a Y i j - B i j| ≤ δ) ∧
    (∀ s b, Prices w (points dual B) s b Set.univ (Q s b)) ∧
    ((((Prices.sum4 Q).orient dual total).compose (augment dual B)).add
      (Quad.fee Y (F.response a Y) F.b)).Ceiling
      (F.base t + (a*a-d*d)/2 - η - 16*((k+1:ℝ)*δ))

theorem Sweeps.valid {t R η : ℝ} (h : Sweeps w F dual t R η) (hw : w.Valid) :
    F.Quadratures tableLaw vector w.due dual total 0 t R η := by
  intro r hr
  obtain ⟨a,d,δ,Y,B,Q,e,j,hf,hp,c⟩ := h r hr
  refine ⟨a,d,δ,Y,B,_,e,j,hf,priced hw hp,?_⟩
  simpa [Moment.Split.allowance] using c

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

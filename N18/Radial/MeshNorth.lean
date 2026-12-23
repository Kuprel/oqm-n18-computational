import N18.Radial.MeshControl

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real N18.Interpolation.LabelLaw.Ball.Offers

theorem blend_repeat (s x : ℝ) : blend s x x = x := by
  unfold blend
  ring

theorem Tile.lat_blend (p : Tile) (R : Frame) :
    blend (p.α R) p.a p.b = latitude R := arm_blend p.vert _

theorem Tile.lon_blend (p : Tile) (R : Frame) :
    blend (p.β R) p.d p.e = longitude R := arm_blend p.horiz _

namespace Grid
variable {I K : Type} {G : Grid I K} {W w : K → ℝ} {ε : ℝ}

structure North (G : Grid I K) (W w : K → ℝ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  knot : ∀ i, G.kind i = (true,true) →
    sin (G.tile i).b ≤ 19/200 ∨ 19/200 ≤ sin (G.tile i).a
  step : ∀ i, G.kind i = (true,true) → 400/381*((G.tile i).b-(G.tile i).a)^2/8 ≤ ε
  atCorners : ∀ i j k, G.sample w W i j k =
    if G.kind i = (true,true) then massAt (chooseSide (G.tile i).a (G.tile i).b j) else 0

theorem North.precise (h : G.North W w ε) :
    G.controls W w (fun x z => z ≤ sizeWeight x ∧ sizeWeight x ≤ z + errorCharge ε x) := by
  intro i R _ hR
  have ht := ((G.tile i).inside hR).1
  by_cases he : G.kind i = (true,true)
  · have hm := mass_error (G.tile i).lat (h.knot i he) ht
    rw [(G.tile i).lat_blend] at hm
    simp only [sizeWeight,atNode,columnValue,errorCharge,Prod.mk.eta,if_pos he,localValue,
      h.atCorners,chooseSide,Bool.false_eq_true,if_false,if_true,bilinear,blend_repeat,
      weight_at R (latitude_eq R).symm]
    exact ⟨sub_nonneg.mp hm.1,by linarith only [hm.2,h.step i he]⟩
  · simp [sizeWeight,atNode,columnValue,errorCharge,he,localValue,h.atCorners,bilinear,blend_repeat]

variable [Fintype I] [Fintype K] [DecidableEq K]

theorem Valid.estimate (C : G.Valid W) (hn : G.North W w ε) {H : K → Slices}
    (hf : ∀ s b (q : Node), q.valid = true → ∀ i,
      G.controls W (fun j => H j s b q i) (fun x z => feature s b q i x ≤ z)) :
    C.rule.Estimate H w ε := by
  have hv := C.apply hn.precise
  have hi : Integrable (errorCharge ε) tableLaw :=
    column_integrable true true (integrable_const _)
  refine ⟨fun s b q hq i => C.apply (hf s b q hq i),?_,errorCharge ε,hi,
    error_nn hn.nonneg,(error_total ε).le,?_⟩
  · filter_upwards [hv] with x hx using hx.1
  · filter_upwards [hv] with x hx using hx.2

end Grid
end Mesh
end
end N18.Interpolation.LabelLaw.Ball

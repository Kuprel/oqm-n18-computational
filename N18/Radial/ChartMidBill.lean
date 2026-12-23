import N18.Radial.ChartMidCellData

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Moment.Envelope

def Prices (w : Site) (Ω : Set (V 89)) (s b : Bool) (E : Set Frame) (Q : Quad 89) :=
  ∀ p ∈ Ω, p 0 = -1 →
    (∫ R in E, w.pay p (tag s b R) ∂uniform) ≤ Q.value p

def cellQuad (L : Strip) (G : Rect 9 9) (ε A N a d : ℝ) (flip : Bool) :=
  (Quad.piece G unity ε N a (slope flip A d a) (a*d^2)).compose L.select

variable {w : Site} {L : Strip} {E : Set Frame} {G : Rect 9 9}
    {A ε lo hi N a d top : ℝ} {flip : Bool} {Ω : Set (V 89)}

theorem CellData.prices (h : CellData w L E G A ε lo hi)
    (hw : w.Valid) (he : MeasurableSet E) (hs : ∀ R ∈ E, L.supports R)
    (hd : 0 < d) (hn : 0 ≤ a) (ha : A * Envelope.factor d top ≤ a)
    (hp : ∀ p ∈ Ω, p 0 = -1 → l1 (L.restrictVec p) ≤ N)
    (ht : ∀ p ∈ Ω, p 0 = -1 → ∀ R ∈ E, ∀ v ∈ Icc lo hi,
      dir flip * Shells.inner (head v (L.waves (Mesh.latitude R) (Mesh.longitude R)))
        (L.restrictVec p) ≤ top) :
    Prices w Ω L.straight L.positive E (cellQuad L G ε A N a d flip) := by
  obtain ⟨f,h,b⟩ := h
  intro p hz hp₀
  have hi : Integrable (fun R => max (Shells.inner (f R) (L.restrictVec p)) 0)
      (uniform.restrict E) := (h.finite.dot _).sup (integrable_zero _ _ _)
  rw [cellQuad,Quad.compose_value,L.select_act,Quad.piece_value]
  refine le_trans ?_ (enclosure h flip hd ?_ ha hn (hp p hz hp₀))
  · refine integral_mono_ae (Site.pay_frame hw _ _ _).integrableOn hi
      (ae_restrict_of_forall_mem he fun R hr => ?_)
    obtain ⟨k,r⟩ := (b R hr).1
    dsimp only
    rw [r]
    exact L.observe_le k w hp₀ (hs R hr)
  · refine ae_restrict_of_forall_mem he fun R hr => ?_
    obtain ⟨⟨k,r⟩,q⟩ := b R hr
    rw [r] at q ⊢
    exact ht p hz hp₀ R hr _ q

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

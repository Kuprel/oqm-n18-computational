import N18.Radial.ChartTwinExcess

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Twin

def ends (I : Interval) (f : Interval → Bool) :=
  f (point I.a) && f (point I.b)

def LinearOn (g : ℝ → ℝ) :=
  ∀ w l h : ℝ, g (blend w l h) = blend w (g l) (g h)

theorem ends_ok {I : Interval} {f : Interval → Bool} {x m : ℝ} {g : ℝ → ℝ}
    (hx : I.Holds x) (h : ends I f = true) (hg : LinearOn g)
    (k : ∀ y, f (point y) = true → m ≤ g (real y)) : m ≤ g x := by
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨w,hw,e⟩ := Chart.Series.exists_blend hx
  rw [← e,hg]
  exact (Mesh.blend_repeat w m).ge.trans (Mesh.blend_mono hw (k _ l) (k _ r))

theorem linear_k (C : Context) (x r y u z t : ℝ) :
    LinearOn (fun k => surplus C x r y u k z t) := by
  intro w a b
  unfold surplus Context.available Context.ask income take blend
  ring

theorem linear_t (C : Context) (x r y u k z : ℝ) :
    LinearOn (fun t => surplus C x r y u k z t) := by
  intro w a b
  unfold surplus Context.ask take blend
  ring

theorem linear_z (C : Context) (x r y u k t : ℝ) :
    LinearOn (fun z => surplus C x r y u k z t) := by
  intro w a b
  unfold surplus Context.available Context.ask income Line.val take response Three.eval blend
  ring

end Twin
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

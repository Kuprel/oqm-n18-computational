import N18.Radial.ChartBalanceControl

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Sample

def map {α β : Type} (f : α → β) (s : Sample α) : Sample β :=
  ⟨f s.x,f s.xx,f s.p,f s.z,f s.u,f s.q,f s.y,f s.v⟩

structure Encodes (V : Sample SeriesData) (t : ℝ) (s : Sample ℝ) : Prop where
  x : Represents V.x t s.x
  xx : Represents V.xx t s.xx
  p : Represents V.p t s.p
  z : Represents V.z t s.z
  u : Represents V.u t s.u
  q : Represents V.q t s.q
  y : Represents V.y t s.y
  v : Represents V.v t s.v

def arc (V : Sample SeriesData) : Arc (Sample Interval) :=
  let B := V.map view
  ⟨B.map Arc.lo,B.map Arc.mid,B.map Arc.hi⟩

def Fits (B : Arc (Sample Interval)) (t : ℝ) (s : Sample ℝ) :=
  ∃ a b c, B.lo.Holds a ∧ B.mid.Holds b ∧ B.hi.Holds c ∧ s = join t a b c

theorem Encodes.fits {V : Sample SeriesData} {t : ℝ} {s : Sample ℝ}
    (h : V.Encodes t s) (ht : t ∈ Icc (0:ℝ) 1) : Fits V.arc t s := by
  obtain ⟨x₀,x₁,x₂,hx₀,hx₁,hx₂,ex⟩ := view_ok ht h.x
  obtain ⟨d₀,d₁,d₂,hd₀,hd₁,hd₂,ed⟩ := view_ok ht h.xx
  obtain ⟨p₀,p₁,p₂,hp₀,hp₁,hp₂,ep⟩ := view_ok ht h.p
  obtain ⟨z₀,z₁,z₂,hz₀,hz₁,hz₂,ez⟩ := view_ok ht h.z
  obtain ⟨u₀,u₁,u₂,hu₀,hu₁,hu₂,eu⟩ := view_ok ht h.u
  obtain ⟨q₀,q₁,q₂,hq₀,hq₁,hq₂,eq⟩ := view_ok ht h.q
  obtain ⟨y₀,y₁,y₂,hy₀,hy₁,hy₂,ey⟩ := view_ok ht h.y
  obtain ⟨v₀,v₁,v₂,hv₀,hv₁,hv₂,ev⟩ := view_ok ht h.v
  refine ⟨⟨x₀,d₀,p₀,z₀,u₀,q₀,y₀,v₀⟩,⟨x₁,d₁,p₁,z₁,u₁,q₁,y₁,v₁⟩,
    ⟨x₂,d₂,p₂,z₂,u₂,q₂,y₂,v₂⟩,⟨hx₀,hd₀,hp₀,hz₀,hu₀,hq₀,hy₀,hv₀⟩,
    ⟨hx₁,hd₁,hp₁,hz₁,hu₁,hq₁,hy₁,hv₁⟩,⟨hx₂,hd₂,hp₂,hz₂,hu₂,hq₂,hy₂,hv₂⟩,?_⟩
  simp only [join,← ex,← ed,← ep,← ez,← eu,← eq,← ey,← ev]

end Sample
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

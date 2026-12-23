import N18.Radial.ChartTinyArchRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def depth (t : ℝ) := 1000000 * (1-t)

/-- A bias interval and a half-open row interval with one source. -/
def Secured (pole : Bool) (l u a b : ℚ) :=
  ∀ {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1),
    bias p ∈ Icc (l:ℝ) u → depth t ∈ Ioc (a:ℝ) b → (pole = true ↔ 99/100 ≤ t) →
    ∀ {E : Set Frame}, Shape E → Bridge.paid hp hq ht E

theorem Belt.secured {C : Belt} {a b : ℚ} {ss : List RunRow} (h : C.check a b ss = true) :
    Secured C.pole C.l C.u a b := by
  intro p t hp hq ht hc hd hi E he
  obtain ⟨l,s,hv,hx⟩ := C.hit h hd
  rw [Belt.accept_eq] at hv
  refine Range.quick_paid hp hq ht hv hc ?_ hi he
  simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  unfold depth at hx
  constructor <;> linarith only [hx.1,hx.2]

namespace Secured
variable {pole : Bool} {l v u a b c : ℚ}

theorem next (h : Secured pole l u a b) (g : Secured pole l u b c) :
    Secured pole l u a c := by
  intro p t hp hq ht hc hd hi E he
  rcases le_or_gt (depth t) (b:ℝ) with e|e
  · exact h hp hq ht hc ⟨hd.1,e⟩ hi he
  exact g hp hq ht hc ⟨e,hd.2⟩ hi he

theorem beside (h : Secured pole l v a b) (g : Secured pole v u a b) :
    Secured pole l u a b := by
  intro p t hp hq ht hc hd hi E he
  rcases le_total (bias p) (v:ℝ) with e|e
  · exact h hp hq ht ⟨hc.1,e⟩ hd hi he
  exact g hp hq ht ⟨e,hc.2⟩ hd hi he

end Secured

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

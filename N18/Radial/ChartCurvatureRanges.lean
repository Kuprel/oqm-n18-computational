import N18.Radial.ChartCurvatureRegion
import N18.Radial.ChartCurvatureOuterGrid
import N18.Radial.ChartFit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Real Mesh Pay N18.Interpolation.LabelLaw.Ball.Offers


open Series (Block)

def bound (P : Bool → Bool → Box.Three) (m : Bool) (d : ℝ) (a b i j : ℕ) (K : ℝ) :=
  ∀ c y : ℝ, |c| < 1 → c ∈ Icc (rad i) (rad j) →
    sin y ∈ Icc (rad a) (rad b) → 0 ≤ cos y → bill P m d c y ≤ K

def Fits (s : Sweep) (m : Bool) (d : ℚ) (a b i j : ℕ) (K : ℚ) :=
  s.tilt = m ∧ s.d = d ∧ s.t0 ≤ resolution a ∧ resolution b ≤ s.t1 ∧
    s.c0 ≤ resolution i ∧ resolution j ≤ s.c1 ∧ s.cap ≤ K

variable {P : Bool → Bool → Box.Three} {s : Sweep} {m : Bool} {d K : ℚ} {a b i j : ℕ}

theorem bound_of (h : s.Covers P) (g : Fits s m d a b i j K) : bound P m d a b i j K := by
  obtain ⟨rfl,rfl,h₁,h₂,h₃,h₄,h₅⟩ := g
  intro c y hc hr ht hy
  simp only [← res_ok] at hr ht
  exact (h c y hc ⟨(Rat.cast_le.mpr h₃).trans hr.1,hr.2.trans (Rat.cast_le.mpr h₄)⟩
    ⟨(Rat.cast_le.mpr h₁).trans ht.1,ht.2.trans (Rat.cast_le.mpr h₂)⟩ hy).trans
      (Rat.cast_le.mpr h₅)

variable {B : Block} {p : Bool} {X Y : Ball.Data} {D H L : ℝ}

theorem small_rad {c : ℕ} (hc : c ≤ 70000) : |rad c| < 1 := by
  rw [abs_of_nonneg (by unfold rad; positivity : 0 ≤ rad c)]
  exact (rad_le hc).trans_lt (by norm_num [rad])

theorem of_bounds (h : inside B p a b i j = true)
    (hb : bound (profiles X Y) false D a b i j H)
    (ht : ∀ c ∈ B.c₀::B.cs, bound (profiles X Y) true D a b c c L) :
    forRegion B p a b i j X Y D H L := by
  refine ⟨h,hb,?_⟩
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  intro c hc y
  exact ht c hc _ y (small_rad ((h.2 c hc).2.trans h.1.1.2.2.2)) ⟨le_rfl,le_rfl⟩

theorem of_band (h : inside B p a b i j = true)
    (hb : bound (profiles X Y) false D a b i j H)
    (ht : bound (profiles X Y) true D a b i j L) :
    forRegion B p a b i j X Y D H L := by
  refine of_bounds h hb ?_
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  intro c hc v y hv hr
  exact ht v y hv ⟨(rad_le (h.2 c hc).1).trans hr.1,hr.2.trans (rad_le (h.2 c hc).2)⟩

def First (T : Profile) (D : ℝ) (ps : List Patch) (B : Block) (H L : ℝ) :=
  Checks B T D ps (27/2000) (9/200) (expense B H L)


end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball

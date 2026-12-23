import N18.Radial.ChartFirstGroup
import N18.Radial.ChartCurvatureRanges

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


def targetMargin (B : Series.Block) (K L : ℕ) : ℚ :=
  ((K/100)*(Pay.resolution B.dc)^2 + (L/100)*(Pay.resolution B.dt)^2)/8

theorem targetMargin_ok (B : Series.Block) (K L : ℕ) :
    (targetMargin B K L : ℝ) = Curvature.expense B (K/100) (L/100) := by
  simp only [targetMargin,Curvature.expense,Rat.cast_div,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_ofNat,Pay.res_ok]

variable {G : Engine} {B : Series.Block} {η : ℚ} {c s depth K L : ℕ}
    {extra : Bool} {Y : Profile} {ps : List Patch}

theorem withTilts (v : List Fast.Test) {ts : List ℕ} (e : v.map Fast.Test.t = ts)
    (h : group G B η c s depth extra v = true) : ForTilts G B η c ts := by
  rw [← e]
  exact group_ok _ _ _ _ _ _ _ _ h

theorem ForTilts.append {u v : List ℕ}
    (hu : ForTilts G B η c u) (hv : ForTilts G B η c v) : ForTilts G B η c (u++v) := by
  intro t ht
  rcases List.mem_append.mp ht with a|a
  · exact hu t a
  · exact hv t a

def ForBiases (G : Engine) (B : Series.Block) (η : ℚ) (cs : List ℕ) :=
  ∀ c ∈ cs, ForTilts G B η c (B.t₀::B.ts)

theorem ForBiases.nil : ForBiases G B η [] := by
  intro _ h
  cases h

theorem ForBiases.cons {cs : List ℕ} (h : ForTilts G B η c (B.t₀::B.ts))
    (rest : ForBiases G B η cs) : ForBiases G B η (c::cs) := by
  intro b hb
  rcases List.mem_cons.mp hb with e|e
  · exact e.symm ▸ h
  · exact rest b e

def Complete (G : Engine) (B : Series.Block) (K L : ℕ) :=
  ForBiases G B (targetMargin B K L) (B.c₀::B.cs)

theorem Complete.first (w : Complete G B K L) (hg : G.Sound Y ps)
    (hu : (G.d:ℝ) < 1) (hp : ps.all Patch.check = true) :
    Curvature.First Y G.d ps B (K/100) (L/100) := by
  intro c hc t ht E ha hw
  rw [← targetMargin_ok]
  exact (w c hc t ht).row hg hu hp ha hw

theorem Complete.inner (w : Complete innerEngine B K L) :
    Curvature.First high (3/50) highPairs B (K/100) (L/100) := by
  have h := w.first Engine.inner (by norm_num [innerEngine]) ((Bool.and_eq_true _ _).mp high_check).1
  simpa only [innerEngine,Rat.cast_div,Rat.cast_ofNat] using h

theorem Complete.outer (w : Complete outerEngine B K L) :
    Curvature.First wide (7/100) outerPairs B (K/100) (L/100) := by
  have h := w.first Engine.outer (by norm_num [outerEngine]) ((Bool.and_eq_true _ _).mp outer_check).1
  simpa only [outerEngine,Rat.cast_div,Rat.cast_ofNat] using h

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

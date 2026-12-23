import N18.Radial.ChartTinySectors

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Fixed Fixed.Interval Real


namespace Dyadic

def grid (n i : ℕ) := (i:ℝ) / 2^n

theorem grid_range {n i : ℕ} (h : i ≤ 2^n) : grid n i ∈ Icc (0:ℝ) 1 := by
  unfold grid
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast h

theorem grid_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : grid n i ≤ grid n j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem grid_succ (n i : ℕ) : grid (n+1) i = grid n i/2 := by
  simp only [grid,pow_succ,div_eq_mul_inv,mul_inv_rev]; ring

theorem mirror {n i : ℕ} (h : i ≤ 2^n) :
    grid n (2^n-i) = 1-grid n i := by
  rw [grid,grid,Nat.cast_sub h,Nat.cast_pow,Nat.cast_ofNat,sub_div,div_self (by positivity)]

def halve (X : Interval) := (one.add X).half.sqrt0.clamp

theorem halve_ok {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    {X : Interval} (hx : X.Holds (Real.cos (π*u))) :
    (halve X).Holds (Real.cos (π*(u/2))) := by
  have z : π*(u/2) ∈ Icc (-(π/2)) (π/2) := by
    constructor
    · linarith only [Real.pi_pos,mul_nonneg Real.pi_pos.le hu.1]
    · linarith only [mul_le_of_le_one_right Real.pi_pos.le hu.2]
  have h := Real.cos_nonneg_of_mem_Icc z
  have eq : (1+Real.cos (π*u))/2 = Real.cos (π*(u/2))^2 := by
    have e := Real.cos_two_mul (π*(u/2))
    rw [show 2*(π*(u/2))=π*u by ring] at e
    linarith only [e]
  have g := (one_ok.add hx).half
  rw [eq] at g
  have g' := g.sqrt0 (sq_nonneg _)
  rw [Real.sqrt_sq h] at g'
  exact g'.clamp ⟨h,Real.cos_le_one _⟩

/-- Exact endpoint enclosures at dyadic angular grids, computed solely
with the fixed point square root and reflection. -/
def cosine : ℕ → ℕ → Interval
  | 0,i => if i = 0 then one else one.opp
  | n+1,i =>
    if i ≤ 2^n then halve (cosine n i)
    else (halve (cosine n (2^(n+1)-i))).opp

theorem cosine_ok (n i : ℕ) (hi : i ≤ 2^n) :
    (cosine n i).Holds (Real.cos (π*grid n i)) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero] at hi
    interval_cases i
    · simpa [cosine,grid] using one_ok
    · simpa [cosine,grid] using one_ok.opp
  | succ n ih =>
    rw [cosine]
    split
    · next h =>
      rw [grid_succ]
      exact halve_ok (grid_range h) (ih i h)
    next h =>
      have k : 2^(n+1)-i ≤ 2^n := by rw [pow_succ]; omega
      have e := (halve_ok (grid_range k) (ih _ k)).opp
      rw [← grid_succ,mirror hi,mul_sub,mul_one,Real.cos_pi_sub,neg_neg] at e
      exact e

theorem decreasing {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (e : u ≤ v) :
    Real.cos (π*v) ≤ Real.cos (π*u) := by
  have g := mul_le_mul_of_nonneg_left e Real.pi_pos.le
  have a := mul_nonneg Real.pi_pos.le hu
  have b := mul_le_of_le_one_right Real.pi_pos.le hv
  exact Real.strictAntiOn_cos.antitoneOn ⟨a,g.trans b⟩ ⟨a.trans g,b⟩ g

def band (n i j : ℕ) : Interval := ⟨(cosine n j).a,(cosine n i).b⟩

theorem band_ok {n i j : ℕ} (h : i ≤ j) (k : j ≤ 2^n) {u : ℝ}
    (hu : u ∈ Icc (grid n i) (grid n j)) : (band n i j).Holds (Real.cos (π*u)) := by
  have a := (grid_range (h.trans k)).1
  have b := (grid_range k).2
  exact ⟨(cosine_ok _ _ k).1.trans (decreasing (a.trans hu.1) b hu.2),
    (decreasing a (hu.2.trans b) hu.1).trans (cosine_ok _ _ (h.trans k)).2⟩

end Dyadic

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

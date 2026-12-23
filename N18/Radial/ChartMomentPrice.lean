import N18.Radial.ChartMomentSplit

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


namespace Split
variable {n k m : ℕ} (F : Split n k m)

/-- The vector that multiplies the features at a point of the cut.
The center and multiplier are data for the current interval of cut masses. -/
def direction (a : ℝ) (u : V k) (y : V m) : V n :=
  fun i => a * act F.U u i + act F.D y i

def price (t a : ℝ) (u : V k) (y : V m) : V n :=
  fun i => act F.K F.b i + F.p*F.q i + (t - inner F.b F.q)*F.l i +
    F.direction a u y i

def base (t : ℝ) :=
  cross F.K F.b F.b/2 + F.p*t + inner F.b F.l * (t-inner F.b F.q)

theorem direction_dot (x : V n) (a : ℝ) (u : V k) (y : V m) :
    inner x (F.direction a u y) =
    a * inner u (pull F.U x) + inner y (pull F.D x) := by
  rw [← commute,← commute]
  simp only [inner,direction,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem price_dot (x : V n) (t a : ℝ) (u : V k) (y : V m) :
    inner x (F.price t a u y) =
      F.flat x t + F.base t + inner x (F.direction a u y) := by
  have e : inner x (F.price t a u y) =
      cross F.K x F.b + F.p*inner x F.q + (t-inner F.b F.q)*inner x F.l +
      inner x (F.direction a u y) := by
    simp only [price,cross,inner,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [e,flat,base,dot_sub,inner_comm F.q x,inner_comm F.l x,inner_comm F.q F.b,inner_comm F.l F.b]
  ring

theorem linearize (x : V n) (t a : ℝ) (u : V k) (y : V m) :
    inner x (F.price t a u y) - F.base t - inner F.b (F.direction a u y) =
      F.flat x t + a * inner u (pull F.U (x-F.b)) + inner y (pull F.D (x-F.b)) := by
  have e := F.direction_dot (x-F.b) a u y
  rw [sub_dot] at e
  rw [price_dot]
  linarith only [e]

/-- Linear tests suffice for every radius in the union of the closed intervals. -/
def Test (x : V n) (cost t R η : ℝ) :=
  ∀ r ∈ Icc (0:ℝ) R, ∃ a d : ℝ, (r-a)^2 ≤ d^2 ∧
    ∀ u : V k, normSq u ≤ 1 → ∃ y : V m,
       inner x (F.price t a u y) - cost - inner F.b (F.direction a u y) + normSq y/2 ≤
         F.base t + (a*a-d*d)/2 - η

theorem endpoint {x : V n} {cost t R η : ℝ} (h : F.Test x cost t R η)
    (hR : Real.sqrt (normSq (pull F.U (x-F.b))) ≤ R) :
    F.signed x t - cost ≤ -η := by
  obtain ⟨u,hu,he⟩ := aligned (pull F.U (x-F.b))
  obtain ⟨a,d,hd,hw⟩ := h _ ⟨Real.sqrt_nonneg _,hR⟩
  obtain ⟨y,hy⟩ := hw u hu
  have e := F.linearize x t a u y
  rw [he] at e
  have sq := Real.sq_sqrt (normSq_nonneg (pull F.U (x-F.b)))
  unfold signed
  linarith only [hy,e,sq,hd,dual_bound (pull F.D (x-F.b)) y]

end Split

end Moment
end
end N18.Interpolation.Shells

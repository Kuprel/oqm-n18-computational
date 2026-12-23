import N18.Radial.ChartTinyRidgeZones

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (Cell Grid)
open Wing.Cell (flag dir)
open Fixed Fixed.Interval

open Cap (envelope envelope_ok unit_abs)

structure Guide where
  low : ℚ
  high : ℚ
  discount : ℚ
  floor : ℚ
  r : ℚ

def Guide.Valid (G : Guide) (Q : Scenario) :=
  Range Q.T G.r ∧ (0:ℝ) ≤ G.discount ∧ (G.discount:ℝ) ≤ 1-Q.T.c ∧
    0 < G.r ∧ (0:ℝ) ≤ G.floor ∧ (G.floor:ℝ) ≤ Q.T.c ∧
    ∀ a, Q.T.mix a Q.step ∈ Icc (G.low:ℝ) G.high

section
variable (J : Cell) (B : Ring)

def axialRange (r : ℚ) :=
  if 6/5*r ≤ J.base B then envelope (dir B-1/20000) (dir B+1/20000)
  else envelope (-1-1/20000) (1+1/20000)

def span (G : Guide) (P Q : Slopes) :=
  Slopes.merged P Q B.C (envelope (start J B G.r) (finish J B G.r))
    (envelope (low J B G.r) (high J B G.r)) (axialRange J B G.r)
    (Series.coefficient (dir B)) (envelope G.low G.high)

def amount (G : Guide) (P Q : Slopes) : ℚ :=
  max 0 (((span J B G P Q).a:ℚ)/Fixed.unit)

theorem axial_ok {T : Tilt} {r : ℚ} (h : Range T r) (hp : 0 < r) {R : Frame} (g : active J B r T R) {a : Bool}
    (he : T.eps R a = sign (flag B)) :
    (axialRange J B r).Holds (axial T.c T.t a) := by
  have u := abs_le.mp (h.axis_rate a)
  unfold axialRange
  split
  · next hr =>
    have e := T.eps_den R a
    rw [he,plus J B h g hr hp,mul_one] at e
    apply envelope_ok
    simp only [dir,Rat.cast_sub,Rat.cast_add,bitSign_eq,e]
    push_cast
    constructor <;> linarith only [u.1,u.2]
  apply envelope_ok
  have e := abs_le.mp (unit_abs (sign_sq a)).le
  push_cast
  constructor <;> linarith only [e.1,e.2,u.1,u.2]

theorem span_ok {Q : Scenario} {G : Guide} (h : G.Valid Q)
    {R : Frame} (hR : Interior R) (g : active J B G.r Q.T R) {a : Bool}
    (he : Q.T.eps R a = sign (flag B)) :
    (span J B G (Slopes.pack B.C Records.polar) (Slopes.pack B.C Q.P.data)).Holds
      (Q.T.rate B.C R a Q.P Q.step) := by
  have e : (Series.coefficient (dir B)).Holds (Q.T.eps R a) := by
    rw [he,← bitSign_eq]
    exact Series.coefficient_ok _
  have hf : 99/100 ≤ Q.T.t := by
    have ht := h.1.upright
    linarith only [ht]
  have hf' : (Source.first Q.T.t).data = Records.polar := by rw [Source.first,if_pos hf]; rfl
  rw [← hf']
  exact Slopes.merged_ok Q.T B.C hR a Q.P Q.step
    (envelope_ok (stars J B h.1 g a)) (envelope_ok (heights J B h.1 g).1)
    (axial_ok J B h.1 h.2.2.2.1 g he) e (envelope_ok (h.2.2.2.2.2.2 a))


end

open Wing (Cell strong)
open Wing.Cell (choice)
variable (B : Ring)

theorem lead {Q : Scenario} {G : Guide} (h : G.Valid Q)
    {R : Frame} (hy : 0 ≤ (strip G.r Q.T B).y R) :
    G.discount * (strip G.r Q.T B).y R ≤ B.y Q.T R + Q.T.offset B.C R B.b := by
  have g := mul_le_mul_of_nonneg_right h.2.2.1 hy
  refine g.trans ?_
  rw [strip_eq] at hy ⊢
  have hy' := (shift_nn h.1.1.1 Q.T B).trans (sub_nonneg.mp hy)
  by_cases he : (B.C.straight,B.b) = (true,true)
  · obtain ⟨a,b⟩ := Prod.mk.inj he
    have c : B.C = .axis := by cases e : B.C <;> simp_all [Circle.straight]
    have hc := mul_nonneg Q.T.bias.1 (show 0 ≤ Hats.height R from abs_nonneg _)
    rw [shift,if_pos he,sub_zero,c,b,Q.T.north_offset]
    linarith only [hc,mul_nonneg Q.T.bias.1 hy']
  have u := h.1.offset R B.C B.b
  rw [B.radius Q.T R hy'] at u
  rw [shift,if_neg he]
  linarith only [u,Q.T.bias.1,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Q.T.bias.2 h.1.1.1) Q.T.bias.1,
    mul_nonneg Q.T.bias.1 h.1.1.1]

variable (J : Cell)
def score (G : Guide) (D : Ball.Data) :=
  amount J B G (Slopes.pack B.C Records.polar) (Slopes.pack B.C D)

theorem raw {Q : Scenario} {G : Guide} (h : G.Valid Q)
    {R : Frame} (hR : Interior R) (g : active J B G.r Q.T R) (hy : 0 ≤ (strip G.r Q.T B).y R) :
    score B J G Q.P.data * (B.y Q.T R + Q.T.offset B.C R B.b) ≤
      Q.f (tag B.C.straight B.b R) := by
  obtain ⟨a,ha,hb⟩ := choice B Q.T R
  have hr : Q.T.branch B.C R B.b a = Q.T.radius B.C R := by
    rw [hb,B.radius Q.T R (by rw [strip_eq] at hy; exact (shift_nn h.1.1.1 _ _).trans (sub_nonneg.mp hy))]
  have hcost := (span_ok J B h hR g ha).1
  have hz : 0 ≤ B.y Q.T R + Q.T.offset B.C R B.b :=
    (mul_nonneg h.2.1 hy).trans (lead B h hy)
  rw [Q.price hR,Q.T.split_branch _ _ _ hr hR Q.P Q.nz,← hr,hb,score,amount,
    Rat.cast_max,Rat.cast_zero,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl hcost) hz) ?_
  rw [mul_max_of_nonneg _ _ hz,mul_zero]
  exact le_add_of_nonneg_right (le_max_left _ _)


end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

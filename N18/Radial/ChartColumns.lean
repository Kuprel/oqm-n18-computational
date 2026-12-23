import N18.Radial.ChartSpan

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

open Phase N18.Interpolation.LabelLaw.Ball.Offers
variable (L : Layout)

def boost (i : Fin 13) (q : Node) (x : ℝ) :=
  (sin x - q.l)/(q.m-q.l:ℝ) +
    min 1 (sin x+L.dy i)*(L.dy i)^2/(8*(q.m-q.l:ℝ))

def slope (i : Fin 13) (q : Node) (x : ℝ) :=
  if rising i q then max 0 (L.boost i q x)
  else if falling i q then max 0 (1 - (sin x - q.m)/(q.r-q.m:ℝ))
  else 0

def term (k : L.Sites) (s b : Bool) (q : Node) (r : Slot) :=
  if k.1 = (s,b) then
    L.slope k.2.1.1 q (L.position k) * majorFactor r L.dx (L.phase k)
  else 0

def columns (k : L.Sites) : Slices :=
  fun s b q r => L.term k s b q r * L.weight k

theorem term_pos (k : L.Sites) (s b : Bool) (q : Node) (r : Slot) :
    0 ≤ L.term k s b q r := by
  unfold term
  split
  · apply mul_nonneg
    · unfold slope
      split_ifs <;> first | exact le_max_left _ _ | exact le_rfl
    · exact add_nonneg (factor_nn _ _) (by positivity)
  · exact le_rfl

theorem columns_pos (k : L.Sites) (r : Bank.Axis) :
    0 ≤ Bank.components (L.columns k) r :=
  mul_nonneg (L.term_pos _ _ _ _ _) (L.weights.positive _).le

theorem sample (v : L.Cells) (s b : Bool) (q : Node) (r : Slot) (u w : Bool) :
    L.grid.sample (fun k => L.columns k s b q r) L.weight v u w =
      L.term (L.location v u w) s b q r := by
  rw [Grid.sample,columns,mul_div_cancel_right₀ _ (L.weights.positive _).ne']
  rfl

theorem sample_pos (v : L.Cells) (s b : Bool) (q : Node) (r : Slot) (u w : Bool) :
    0 ≤ L.grid.sample (fun k => L.columns k s b q r) L.weight v u w := by
  rw [L.sample]
  exact L.term_pos _ _ _ _ _

theorem sample_eq {v : L.Cells} {s b : Bool} (h : L.grid.kind v = (s,b))
    (q : Node) (r : Slot) (u w : Bool) :
    L.grid.sample (fun k => L.columns k s b q r) L.weight v u w =
      L.slope v.2.1.1 q (chooseSide (L.grid.tile v).a (L.grid.tile v).b u) *
        majorFactor r ((L.grid.tile v).e-(L.grid.tile v).d)
          (chooseSide (L.grid.tile v).d (L.grid.tile v).e w) := by
  have f : (L.location v u w).1 = (s,b) := h
  have e : (L.grid.tile v).e - (L.grid.tile v).d = L.dx := L.xGap _
  rw [L.sample,term,if_pos f,L.position_eq,L.phase_eq,e]
  rfl

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball

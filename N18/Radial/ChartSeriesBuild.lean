import N18.Radial.ChartSeriesTree

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


def zoom (b : Bool) (x : ℝ) := if b then 2*x-1 else 2*x

theorem zoom_ok (b : Bool) (x : ℝ) : mapHalf b (zoom b x) = x := by
  cases b <;> simp only [mapHalf,zoom,Bool.false_eq_true,if_false,if_true] <;> ring

def guardBits : ℤ := 1048576

def compile : List ℕ → List Interval → Tree
  | [],p => Tree.terminal (p.map fun c => c.quo guardBits)
  | n::ns,p => Tree.merge (compile ns (truncate n (rebase false p)))
    (compile ns (truncate n (rebase true p)))

theorem compile_ok (steps : List ℕ) {p : List Interval} {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (h : Covers p x (guardBits*y)) :
    (compile steps p).Fits x y := by
  induction steps generalizing p x with
  | nil =>
    have hn : 0 < guardBits := by decide
    have u := reduce_ok h hn
    rw [mul_div_cancel_left₀ _ (show (guardBits:ℝ) ≠ 0 by exact_mod_cast hn.ne')] at u
    exact Tree.terminal_ok hx u
  | cons n ns ih =>
    have side (b : Bool) (hb : zoom b x ∈ Icc (0:ℝ) 1) :
        (compile ns (truncate n (rebase b p))).Fits (zoom b x) y := by
      apply ih hb
      apply truncate_ok n hb
      apply rebase_ok
      rwa [zoom_ok]
    apply Tree.merge_ok
    · intro h₀
      exact side false (show 2*x ∈ Icc (0:ℝ) 1 from
        ⟨by linarith only [hx.1],by linarith only [h₀]⟩)
    · intro h₁
      exact side true (show 2*x-1 ∈ Icc (0:ℝ) 1 from
        ⟨by linarith only [h₁],by linarith only [hx.2]⟩)

def make (steps : List ℕ) (p : Power.P) := compile steps (encode guardBits p)

theorem make_ok (steps : List ℕ) (p : Power.P) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (make steps p).Fits x (Power.val x p) :=
  compile_ok steps hx (encode_ok _ _ _)

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyDues

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

/-- Construct provisional Schur weights from the controls. Every
control, including any having zero denominator, is then checked. -/
def ask (i : KeyId) : ℚ → ℚ → List Pass → ℚ
  | m,b,[] => max (1/1000000000000) (m^2/b)
  | m,b,j::js =>
      let x := m+j.mass i
      max (max (m^2/b) (m*x/(b+j.a*j.mass i))) (ask i x (b+j.fee i) js)

def weights (p : Vector) (es : List Edge) : Vector :=
  cache fun i => ask i 0 0 (plan p es i)

def valid (U : Cells) (p r : Vector) (es : List Edge) :=
  let w := prices U r
  verify p r es && (List.finRange 22).all (fun i => decide (w i ≤ p i))

def test (U : Cells) (n : ℕ) (p : Vector) (es : List Edge) :=
  let ts := peel U n es
  valid U p (weights p ts) ts

variable {U : Cells} {K : Rates} {p r : Vector} {es : List Edge}
    {A : Set Table} {d : Table → ℝ} {n : ℕ}

theorem valid_ok (h : Fits U K) (v : valid U p r es = true) :
    verify p r es = true ∧ ∀ i, quote K (spread r) i ≤ flat p i := by
  obtain ⟨yes,rows⟩ := (Bool.and_eq_true ..).mp v
  refine ⟨yes,fun i => (row h r i).trans ?_⟩
  rw [flat,flat]
  exact_mod_cast of_decide_eq_true (List.all_eq_true.mp rows i.1 (List.mem_finRange i.1))

theorem test_ok (h : Fits U K) (v : test U n p es = true) (ha : Obstruction K d A)
    (g : Covers A d es) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hm : Measurable d) (hi : Integrable d tableLaw) (hn : ∀ x, 0 ≤ d x) : False := by
  unfold test at v
  obtain ⟨yes,rows⟩ := valid_ok h v
  exact (peel_ok h ha n g).reject yes ha hk hs rows hm hi hn

end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

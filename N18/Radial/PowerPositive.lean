import N18.Radial.PowerList

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Power

def atRat (x : ℚ) : P → ℚ
  | [] => 0
  | a::p => a + x*atRat x p

theorem atRat_val (x : ℚ) (p : P) : (atRat x p:ℝ) = val x p := by
  induction p with
  | nil => simp [atRat,val]
  | cons a p ih => rw [atRat,Rat.cast_add,Rat.cast_mul,ih,val]

def positive (p : P) := p.all (fun c => decide (0 ≤ c))

theorem positive_val {p : P} (hp : positive p = true) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ val y p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    have h : 0 ≤ a ∧ positive p = true := by simpa [positive] using hp
    rw [val]
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hy (ih h.2))

/-- Clear the denominator of the substitution x=(l+r*y)/(1+y). -/
def clear (l r : ℚ) : P → P × P
  | [] => ([],[1])
  | a::p =>
    let b := clear l r p
    let d := mul [1,1] b.2
    (add (scale a d) (mul [l,r] b.1),d)

theorem val_line (l r : ℚ) (y : ℝ) : val y [l,r] = (l:ℝ)+y*r := by
  rw [val,atom_val]

theorem cleared (l r : ℚ) (p : P) (x y : ℝ)
    (he : x*(1+y) = (l:ℝ)+y*r) (hy : 0 ≤ y) :
    val y (clear l r p).1 = val x p*val y (clear l r p).2 ∧
    0 < val y (clear l r p).2 := by
  induction p with
  | nil => simp [clear,val]
  | cons a p ih =>
    simp only [clear,val_add,val_mul,val_line,val_scale,Rat.cast_one,mul_one]
    rw [ih.1,val,← he]
    exact ⟨by ring,mul_pos (by linarith only [hy]) ih.2⟩

def onPiece (l r : ℚ) (p : P) :=
  decide (0 ≤ atRat r p) && positive (clear l r p).1

theorem onPiece_val {l r : ℚ} {p : P} (hp : onPiece l r p = true)
    {x : ℝ} (hx : x ∈ Icc (l:ℝ) r) : 0 ≤ val x p := by
  simp only [onPiece,Bool.and_eq_true,decide_eq_true_eq] at hp
  rcases hx.2.eq_or_lt with he|he
  · rw [he,← atRat_val]
    exact_mod_cast hp.1
  let y := (x-l)/(r-x)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr he.le)
  have aux : x*(1+y) = (l:ℝ)+y*r := by
    unfold y
    field_simp
    ring
  have h := positive_val hp.2 hy
  obtain ⟨e,hs⟩ := cleared l r p x y aux hy
  rw [e] at h
  exact nonneg_of_mul_nonneg_left h hs

def onRange (p : P) : ℕ → ℚ → ℚ → Bool
  | 0,l,r => onPiece l r p
  | d+1,l,r =>
    onPiece l r p || (onRange p d l ((l+r)/2) && onRange p d ((l+r)/2) r)

theorem onRange_val {p : P} {d : ℕ} {l r : ℚ} (h : onRange p d l r = true)
    {x : ℝ} (hx : x ∈ Icc (l:ℝ) r) : 0 ≤ val x p := by
  induction d generalizing l r with
  | zero => exact onPiece_val h hx
  | succ d ih =>
    rw [onRange,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with hp|⟨ha,hb⟩
    · exact onPiece_val hp hx
    rcases le_total x (((l+r)/2:ℚ):ℝ) with hl|hr
    · exact ih ha ⟨hx.1,hl⟩
    · exact ih hb ⟨hr,hx.2⟩

end Power

end
end N18.Interpolation.LabelLaw.Ball

import N18.Harmonic.Transfer

/-!
# The compact set of grid fractions

The extra real coordinate permits a downward adjustment by at most
the integral of the absolute price. This keeps the set compact.
-/
noncomputable section
namespace N18.Harmonic
open Set

abbrev Fractions := Lat → Ray → ℝ
def payment (g : Grid) (P x : Fractions) := expect g fun p r => P p r * x p r
def budget (g : Grid) (P : Fractions) := expect g fun p r => |P p r|

def cube (g : Grid) (P : Fractions) :=
  (Icc (0 : Fractions) 1) ×ˢ Icc (0:ℝ) (budget g P)

def place (g : Grid) (P : Fractions) (x : Fractions × ℝ) : Vec × ℝ :=
  (reduced (moment g x.1), payment g P x.1 - x.2)

theorem cube_compact (g : Grid) (P : Fractions) : IsCompact (cube g P) := by
  exact isCompact_Icc.prod isCompact_Icc

theorem cube_convex (g : Grid) (P : Fractions) : Convex ℝ (cube g P) := by
  exact (convex_Icc _ _).prod (convex_Icc _ _)

theorem total_cont {α X : Type} [TopologicalSpace X] (l : List α) (f : X → α → ℝ)
    (h : ∀ i, Continuous (fun x => f x i)) : Continuous (fun x => total l (f x)) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [total_cons]
    exact (h a).add ih

theorem payment_cont (g : Grid) (P : Fractions) : Continuous (payment g P) := by
  unfold payment expect
  apply total_cont
  intro p
  apply Continuous.mul _ continuous_const
  apply total_cont
  intro r
  exact continuous_const.mul ((continuous_apply r).comp (continuous_apply p))

theorem moment_cont (g : Grid) (i : Ix) :
    Continuous (fun x => moment g x i) := payment_cont g (fun p r => feature p r i)

theorem place_cont (g : Grid) (P : Fractions) : Continuous (place g P) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact ((moment_cont g i).comp continuous_fst).sub
      (continuous_const.mul ((moment_cont g (i.1,true,true)).comp continuous_fst))
  · exact ((payment_cont _ _).comp continuous_fst).sub continuous_snd

theorem payment_combo (g : Grid) (P x y : Fractions) (a b : ℝ) :
    payment g P (a • x+b • y) = a*payment g P x + b*payment g P y := by
  unfold payment
  rw [← expect_mul,← expect_mul,← expect_add]
  refine expect_congr fun p _ r _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem moment_combo (g : Grid) (x y : Fractions) (a b : ℝ) (i : Ix) :
    moment g (a • x+b • y) i = a*moment g x i+b*moment g y i :=
  payment_combo g (fun p r => feature p r i) x y a b

theorem place_combo (g : Grid) (P : Fractions) (x y : Fractions × ℝ) (a b : ℝ) :
    place g P (a • x+b • y) = a • place g P x+b • place g P y := by
  apply Prod.ext
  · funext i
    simp only [place,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      reduced,moment_combo]
    ring
  · simp only [place,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      payment_combo]
    ring

theorem place_convex (g : Grid) (P : Fractions) : Convex ℝ (place g P '' cube g P) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
  exact ⟨_,cube_convex g P hx hy ha hb he,place_combo ..⟩

theorem budget_nn (g : Grid) (P : Fractions) : 0 ≤ budget g P :=
  expect_nonneg (g:=g) (f:=fun p r => |P p r|) fun _ _ _ _ => abs_nonneg _

theorem payment_le {x : Fractions} (hx : x ∈ Icc (0 : Fractions) 1) (g : Grid) (P : Fractions) :
    payment g P x ≤ budget g P := by
  apply expect_mono
  intro p _ r _
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hx.1 p r)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hx.2 p r))

#print axioms place_convex
end N18.Harmonic

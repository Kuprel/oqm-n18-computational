import N18.Radial.ResponseData
import N18.Radial.PowerPositive

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Power

def synthetic (r : ℚ) : P → ℚ × P
  | [] => (0,[])
  | a::p =>
    let t := synthetic r p
    (a+r*t.1,t.1::t.2)

def cofactor (p : P) : P :=
  ([0,1/2,-(1/2),37/40,-(37/40)] : P).foldl (fun q r => (synthetic r q).2) p

def D : P := [0,(1/2)^2*(37/40)^2,0,-((1/2)^2+(37/40)^2),0,1]

theorem D_val (x : ℝ) : val x D = roots x := by
  simp only [D,val,roots]
  push_cast
  ring

def factorTest (d : ℕ) (p f q : P) : Bool :=
  eq p (mul f q) && onRange q d (-1) 1

theorem factor_of_check {d : ℕ} {p f q : P} (h : factorTest d p f q = true)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : ∃ a, 0 ≤ a ∧ val x p = val x f*a := by
  rw [factorTest,Bool.and_eq_true] at h
  have hi : x ∈ Icc ((-1:ℚ):ℝ) ((1:ℚ):ℝ) := by simpa using hx
  exact ⟨val x q,onRange_val h.2 hi,(same x h.1).trans (val_mul x _ _)⟩

end Power
namespace Data
open Power

def radial (d : Data) := Power.sub d.R [0,d.ρ]

def gap (d : Data) :=
  Power.sub (pow d.radial 2) (add (pow d.U 2) (mul sphere (pow d.V 2)))

def checkSigns (d : Data) (n : ℕ) : Bool :=
  decide (0 ≤ d.ρ) &&
  factorTest n (add d.K d.L) D (cofactor (add d.K d.L)) &&
  factorTest n (Power.sub d.K d.L) D (cofactor (Power.sub d.K d.L)) &&
  factorTest n d.radial [0,1] (d.radial.drop 1) &&
  factorTest n d.gap [0,0,1] (d.gap.drop 2)

theorem radial_val (d : Data) (x : ℝ) : val x d.radial = val x d.R - d.ρ*x := by
  rw [radial,val_sub,val_line,Rat.cast_zero,zero_add,mul_comm x]

theorem gap_val (d : Data) (x : ℝ) :
    val x d.gap = (val x d.R-d.ρ*x)^2-((val x d.U)^2+(1-x^2)*(val x d.V)^2) := by
  rw [gap,val_sub,val_add,val_pow,val_pow,val_mul,val_pow,val_sphere,radial_val]

theorem signs {d : Data} {n : ℕ} (h : d.checkSigns n = true) : d.Signs := by
  simp only [checkSigns,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hρ,ha⟩,hb⟩,hc⟩,he⟩ := h
  refine ⟨by exact_mod_cast hρ,?_,?_,?_,?_⟩
  · intro x hx
    simpa only [val_add,D_val] using factor_of_check ha hx
  · intro x hx
    simpa only [val_sub,D_val] using factor_of_check hb hx
  · intro x hx
    simpa only [radial_val,id_val] using factor_of_check hc hx
  · intro x hx
    obtain ⟨a,ha',eq⟩ := factor_of_check he hx
    have hs : val x [0,0,1] = x^2 := by rw [val,id_val,Rat.cast_zero,zero_add,sq]
    rw [gap_val,hs] at eq
    exact sub_nonneg.mp (eq.symm ▸ mul_nonneg (sq_nonneg x) ha')

end Data

end
end N18.Interpolation.LabelLaw.Ball

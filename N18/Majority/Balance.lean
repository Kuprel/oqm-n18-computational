import N18.Majority.Mesh
import N18.Majority.Large

/-! # From integer areas to total pair mass -/
noncomputable section
namespace N18.Majority
open Harmonic (U M total prob u_pos m_pos)
variable {p : Hat} {hs : List Hat} {v w : Place → ℕ}

theorem Hat.good_span (a : p.good = true) : 0 < p.span := (of_decide_eq_true a).1

theorem Hat.part_real (p : Hat) (k : Pos) : (p.part k:ℝ)/p.span = p.hat k := by
  simp only [part,hat,u,v,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_div,ite_div,zero_div]

theorem width_pos : 0 < (widthDen:ℝ) := by norm_num [widthDen]
theorem value_pos : 0 < (valueDen:ℝ) := by norm_num [valueDen,widthDen,U]

theorem Hat.units_real (a : p.good = true) (k : Pos) :
    (p.units k:ℝ)/valueDen = p.weight*p.hat k/4 := by
  have h := of_decide_eq_true a
  have d : (↑(widthDen / p.span) : ℝ)*(p.span:ℝ) = widthDen := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)
  have hp : 0 < (p.span:ℝ) := Nat.cast_pos.mpr h.1
  have := u_pos
  have := width_pos
  rw [← p.part_real]
  unfold units valueDen weight
  push_cast
  field_simp
  rw [← d]
  ring

def unpackVec (v : Place → ℕ) : Vec := fun i => (v i:ℝ) / valueDen
def reference (hs : List Hat) : Vec := fun i => total hs fun p => p.weight*p.hat i.1/4

theorem counted {hs : List Hat} (h : ∀ p ∈ hs, p.good = true) :
    unpackVec (rawVec (counts hs)) = reference hs := by
  funext i
  simp only [unpackVec,rawVec,counts,Harmonic.vget,Vector.getElem_ofFn,reference]
  induction hs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,Harmonic.total_cons]
    rw [Hat.units_real (h _ (by simp)),ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem dot_real (v : Place → ℕ) :
    pairing rho (unpackVec v) = (dotN reserveN v:ℝ)/(weightDen*valueDen) := by
  simp only [dotN,indices_sum,Nat.cast_sum,Nat.cast_mul,Harmonic.sum_divide,pairing,rho,unpackVec]
  exact Fintype.sum_congr _ _ fun i => by ring

theorem normalized (a : dotN reserveN v = weightDen*valueDen) :
    pairing rho (unpackVec v) = 1 := by
  have := value_pos
  have k : 0 < (weightDen:ℝ) := by norm_num [weightDen]
  rw [dot_real,a,Nat.cast_mul,div_self (mul_pos k value_pos).ne']

theorem pair_real (b : Matrix) (v w : Place → ℕ) :
    joint (coeff b) (unpackVec v) (unpackVec w) =
      (pairTotal b v w:ℝ)/(U*valueDen^2) := by
  simp only [pairTotal,indices_sum,Nat.cast_sum,Nat.cast_mul,Harmonic.sum_divide,joint,coeff,unpackVec]
  exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by ring

theorem balances_ok {m : Model} (a : dotN reserveN v = weightDen*valueDen)
    (h : balances v w m = true) : main m (unpackVec v) (unpackVec w) = 1 := by
  simp only [balances,Bool.and_eq_true,decide_eq_true_eq] at h
  have k := congrArg (Nat.cast : ℕ → ℝ) h.2
  push_cast at k
  simp only [main,Model.full,Bool.false_eq_true,↓reduceIte,joint_augmented,normalized a,
    pair_real,prob,one_mul,mul_one]
  have := value_pos
  have := u_pos
  have := m_pos
  field_simp
  linarith only [k]

#print axioms balances_ok
end N18.Majority

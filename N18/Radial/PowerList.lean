import N18.Radial.MixedMoment

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Power

abbrev P := List ℚ

/-- Coefficients stored low degree first. -/
def val (x : ℝ) : P → ℝ
  | [] => 0
  | a :: p => (a:ℝ) + x*val x p

def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::add p q

def scale (c : ℚ) (p : P) := p.map fun a => c*a

def sub (p q : P) : P := add p (scale (-1) q)

def shift : ℕ → P → P
  | 0,p => p
  | n+1,p => 0::shift n p

def mul : P → P → P
  | [], _ => []
  | a::p,q => add (scale a q) (0::mul p q)

def pow (p : P) : ℕ → P
  | 0 => [1]
  | n+1 => mul p (pow p n)

def compose (p : P) : P → P
  | [] => []
  | a::q => add [a] (mul p (compose p q))

def vanish (p : P) : Bool := p.all (fun c => c == 0)

def eq (p q : P) := vanish (sub p q)

variable (x : ℝ)

theorem val_add (p q : P) : val x (add p q) = val x p+val x q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q =>
      rw [add,val,ih,val,val,Rat.cast_add]
      ring

theorem val_scale (c : ℚ) (p : P) : val x (scale c p) = (c:ℝ)*val x p := by
  induction p with
  | nil => simp [scale,val]
  | cons a p ih =>
    change val x (c*a::scale c p) = _
    rw [val,ih,val,Rat.cast_mul]
    ring

theorem val_sub (p q : P) : val x (sub p q) = val x p-val x q := by
  rw [sub,val_add,val_scale,Rat.cast_neg,Rat.cast_one]
  ring

theorem val_shift (n : ℕ) (p : P) : val x (shift n p) = x^n*val x p := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [shift,val,ih,Rat.cast_zero,pow_succ]
    ring

theorem val_mul (p q : P) : val x (mul p q) = val x p*val x q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih =>
    rw [mul,val_add,val_scale,val,ih,val,Rat.cast_zero]
    ring

theorem val_pow (p : P) (n : ℕ) : val x (pow p n) = val x p^n := by
  induction n with
  | zero => simp [pow,val]
  | succ n ih =>
    rw [pow,val_mul,ih,pow_succ']

theorem val_compose (p q : P) : val x (compose p q) = val (val x p) q := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    rw [compose,val_add,val_mul,ih,val,val,val,mul_zero,add_zero]

theorem zero {p : P} (h : vanish p = true) : val x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a = 0 ∧ vanish p = true := by simpa [vanish] using h
    rw [val,ha.1,ih ha.2,Rat.cast_zero,mul_zero,add_zero]

theorem same {p q : P} (h : eq p q = true) : val x p = val x q := by
  have hh := zero x (p := sub p q) h
  rwa [val_sub,sub_eq_zero] at hh

theorem cont (p : P) : Continuous fun x => val x p := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

theorem atom_val (a : ℚ) : val x [a] = a := by simp [val]
theorem id_val : val x [0,1] = x := by simp [val]

end Power

end
end N18.Interpolation.LabelLaw.Ball

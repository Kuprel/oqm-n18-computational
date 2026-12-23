import N18.Harmonic.LargeCuts

/-!
# Interpolation of the small-cut invoices

The grid, the law, the two price functions and the coefficients
are all recorded separately. At every interpolation use the same
weights for the demand, the price and the rows of the matrix.
-/
noncomputable section
namespace N18.Harmonic

def Mix.vec (u : Mix) (v w : Vec) : Vec := fun i => u.avg (v i) (w i)
def Mix.rate (u : Mix) (v w : Bool → Fractions) : Bool → Fractions :=
  fun s p r => u.avg (v s p r) (w s p r)
def Mix.law (u : Mix) (v w : Bool → Matrix) : Bool → Matrix :=
  fun s i => u.vec (v s i) (w s i)

theorem Mix.pair (u : Mix) (v w x : Vec) :
    pairing (u.vec v w) x = u.avg (pairing v x) (pairing w x) := by
  simp only [pairing,vec,u.sum,u.mul]

theorem Mix.joint (u : Mix) (A B : Matrix) (x y : Vec) :
    Harmonic.joint (fun i => u.vec (A i) (B i)) x y =
      u.avg (Harmonic.joint A x y) (Harmonic.joint B x y) := by
  simp only [Harmonic.joint,vec,u.sum,u.mul]

theorem Mix.expect (u : Mix) (g : Grid) (x y : Fractions) :
    Harmonic.expect g (fun p r => u.avg (x p r) (y p r)) =
      u.avg (Harmonic.expect g x) (Harmonic.expect g y) := by
  simp only [avg,expect_add,expect_mul]

theorem Mix.score (u : Mix) (g : Grid) (x y : Fractions) (v w : Vec) :
    Harmonic.expect g (Harmonic.score 1 (u.vec v w) (fun p r => u.avg (x p r) (y p r))) ≤
      u.avg (Harmonic.expect g (Harmonic.score 1 v x)) (Harmonic.expect g (Harmonic.score 1 w y)) := by
  rw [← u.expect]
  refine expect_mono fun p _ r _ => ?_
  simp only [Harmonic.score,one_mul,u.pair]
  exact u.clip ..

def chargeRow (A : Bool → Matrix) (δ : ℝ) (v : Vec) (i : Ix) (s : Bool) : Vec :=
  fun k => (if s then 0 else v k) + (δ/rho i)*A s i k

def Invoices (g : Grid) (δ : ℝ) (A : Bool → Matrix) (v : Vec) (P : Bool → Fractions) :=
  ∀ i, 0 < reserve i →
    expect g (score 1 (chargeRow A δ v i false) (P false)) +
    expect g (score 1 (chargeRow A δ v i true) (P true)) ≤ 1+(δ/rho i)*v i

variable {g : Grid} {δ : ℝ} {v w : Vec} {A B : Bool → Matrix} {P Q : Bool → Fractions}

theorem Invoices.mix (h : Invoices g δ A v P) (k : Invoices g δ B w Q) (u : Mix) :
    Invoices g δ (u.law A B) (u.vec v w) (u.rate P Q) := by
  intro i hi
  have he (s : Bool) : chargeRow (u.law A B) δ (u.vec v w) i s =
      u.vec (chargeRow A δ v i s) (chargeRow B δ w i s) := by
    funext j
    cases s <;> simp only [chargeRow,Mix.vec,Mix.law,u.add,u.const_mul,
      Bool.false_eq_true,↓reduceIte,u.same]
  have aux (s : Bool) := u.score g (P s) (Q s) (chargeRow A δ v i s) (chargeRow B δ w i s)
  rw [he,he]
  refine (add_le_add (aux false) (aux true)).trans ?_
  rw [← u.add]
  refine (u.mono (h i hi) (k i hi)).trans_eq ?_
  rw [u.add,u.same,u.const_mul]
  rfl

theorem Invoices.same (h : Invoices g δ A v P) (k : Invoices g δ A w Q) (u : Mix) :
    Invoices g δ A (u.vec v w) (u.rate P Q) := by
  have e : u.law A A = A := by funext s i j; simp [Mix.law,Mix.vec]
  simpa only [e] using h.mix k u

def DueTable (l : Law) (d : Dir) (j : Bool) := Due j l d
def priceAt (v : String) (d : Dir) := mark (Shield.prices v.toUTF8 d)
def interpolated (v : String) {xs : List Dir} {t h : ℝ} (w : Through xs t h) :=
  w.u.vec (priceAt v w.p) (priceAt v w.q)

theorem price_flat (v : String) {xs : List Dir} {t h : ℝ} (w : Through xs t h) :
    Flat (interpolated v w) := (flat_mark _).mix (flat_mark _) w.u

theorem interpolated_ok {t h : ℝ} (w : Through (extended g.tilt) t h)
    {l : Law} {s : String} (hk : ∀ d ∈ extended g.tilt, coversSmall g l δ d (priceAt s d)) :
    Invoices g δ l.full (interpolated s w) (w.u.rate (DueTable l w.p) (DueTable l w.q)) :=
  Invoices.same (v:=priceAt s w.p) (w:=priceAt s w.q) (P:=DueTable l w.p) (Q:=DueTable l w.q)
    (hk _ w.pair.mem.1) (hk _ w.pair.mem.2) w.u

#print axioms Invoices.mix
end N18.Harmonic

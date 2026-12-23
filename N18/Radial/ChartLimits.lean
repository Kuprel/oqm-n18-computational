import N18.Radial.ChartCross

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

structure Matrix (A : ArrayK) (r : ℝ) (ps : List Patch) : Prop where
  valid : ps.all Bank.matchPair = true
  pos : ∀ i j, 0 ≤ A i j
  covers : ∀ i j, Bank.both r ps i j ≤ charges A i j

def inner (c : ℕ) := words Bank.baseWords Bank.highWords (gridRatio c 60000)
def outer (c : ℕ) := words Bank.baseWords Bank.wideWords (gridRatio c 70000)

theorem has_inner (c : ℕ) : Matrix (inner c) (Mesh.rad c / (3/50)) highPairs :=
  ⟨Bank.known_high,nonnegative _ _ _,major Bank.baseWords_checked Bank.highWords_checked (grid_inner c)⟩

theorem has_outer (c : ℕ) : Matrix (outer c) (Mesh.rad c / (7/100)) outerPairs :=
  ⟨Bank.known_wide,nonnegative _ _ _,major Bank.baseWords_checked Bank.wideWords_checked (grid_outer c)⟩

variable {A : ArrayK} {r : ℝ} {ps : List Patch}

def system (h : Matrix A r ps) :=
  Bank.factor L.columns L.payload (charges_ok A h.pos) h.valid h.covers L.columns_pos

def limit (A : ArrayK) (q : ℤ) (k : Bank.Axis) :=
  mixed (Fixed.rate A k) (q + extra L) (Fixed.base A k) (zeroTotal L)

theorem limit_ok (h : Matrix A r ps) {δ : ℝ} {q : ℤ} (hq : δ ≤ mass q) (k : Bank.Axis) :
    (system L h).limit δ k ≤ real (limit L A q k) := by
  apply le_trans _ (mixed_ok _ _ _ _)
  rw [mass_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hq (extra_ok L)) (rate_nn A k))
    (mul_le_mul_of_nonneg_left (zero_ok L) (base_nn A k))

variable {R : Type} [LinearOrder R] (S : L.Sites → Share R)

def moments (k : R) (a : Bank.Axis) := mass (allocation L S k a)

theorem charged (h : Matrix A r ps) (hs : valid L S)
    {δ : ℝ} {q : ℤ} (hq : δ ≤ mass q) :
    Mesh.Grid.Tickets (system L h) (assigned L S hs) (moments L S) (fun k => real (limit L A q k)) δ :=
  ⟨allocate_ok L S hs,limit_ok L h hq⟩

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball

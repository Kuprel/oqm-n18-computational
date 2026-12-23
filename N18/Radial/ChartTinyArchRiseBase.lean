import N18.Radial.ChartTinyArchTugRows
import N18.Radial.ChartTinyDeltaLoft

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

def fees (q : ℚ) (d : Table → ℝ) (x : Table) := d x / q

def enlarged (q : ℚ) (e : Envelope) : Envelope :=
  { e with mass := Vector.ofFn fun i => q * e.mass.get i }

def raiseBy (q : ℚ) (b : Block) : Block := { b with e := enlarged q b.e }

def lengthen (q : ℚ) (bs : List Block) := bs.map (raiseBy q)

theorem factor_cap (q : ℚ) (e : Envelope) (i : Axis) :
    (enlarged q e).cap i = q * e.cap i := by
  rw [Envelope.cap,enlarged,Native.get_ofFn,Envelope.cap,mul_left_comm]

theorem factor_mass (q : ℚ) (b : Block) (i : Axis) :
    ((raiseBy q b).mass i:ℝ) = q * (b.mass i:ℝ) := by
  rw [mass_eq,mass_eq,raiseBy,factor_cap,Rat.cast_mul,mul_assoc]

theorem upper (q : ℚ) (e : Envelope) (p : Values) :
    (enlarged q e).upper p = e.upper p := rfl

theorem bid (q : ℚ) (b : Block) (w : Values) :
    (raiseBy q b).bid w = b.bid w := rfl

theorem factor_totals (q : ℚ) (bs : List Block) (i : Axis) :
    vector (TinyNative.Delta.totals (lengthen q bs)) i = q * vector (TinyNative.Delta.totals bs) i := by
  induction bs with
  | nil => simp [lengthen,TinyNative.Delta.totals,vector_create]
  | cons b bs ih =>
    change vector (TinyNative.Delta.totals (raiseBy q b :: lengthen q bs)) i = _
    rw [total_cons,total_cons,factor_mass,ih,mul_add]

theorem trim (q : ℚ) (bs : List Block) (p : Values) :
    sift (lengthen q bs) p = lengthen q (sift bs p) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change sift (raiseBy q b :: lengthen q bs) p = lengthen q (sift (b::bs) p)
    rw [sift,sift]
    by_cases e : 0 < b.limit p
    · simp only [List.filterMap_cons,Block.trim,show (raiseBy q b).limit p = b.limit p by rfl,if_pos e]
      exact congrArg (List.cons (raiseBy q {b with frac := b.limit p})) ih
    simp only [List.filterMap_cons,Block.trim,show (raiseBy q b).limit p = b.limit p by rfl,if_neg e]
    exact ih

def Limit (q : ℚ) (A : Set Table) (c : Values) := ∀ i, Cap.twin (masses A) i / q ≤ vector c i

def Seen (q : ℚ) (d : Table → ℝ) (A : Set Table) (bs : List Block) :=
  Covered (fees q d) A (lengthen q bs)

theorem Seen.totals {q : ℚ} (hq : 0 < q) {d : Table → ℝ} {A : Set Table} {bs : List Block}
    (h : Seen q d A bs) : Limit q A (TinyNative.Delta.totals bs) := by
  intro i
  apply (div_le_iff₀' (Rat.cast_pos.mpr hq : (0:ℝ)<q)).mpr
  rw [← factor_totals]
  exact Covered.totals h i

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

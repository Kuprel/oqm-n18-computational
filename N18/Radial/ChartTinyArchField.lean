import N18.Radial.ChartTinyArchVerified

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


structure Range where
  c₁ : ℚ
  c₂ : ℚ
  t₁ : ℚ
  t₂ : ℚ
  pole : Bool

namespace Range
variable (v : Range)

def baseFrame := TinyNative.Delta.base (TinyNative.Cap.envelope v.c₁ v.c₂)
  (TinyNative.Cap.envelope v.t₁ v.t₂)

def books : TinyNative.Delta.Rates :=
  ⟨Native.book (if v.pole then Records.polar else Records.low),
    Native.book Records.outer,TinyNative.encode (100/7)⟩

def kernel := Cap.FastCheck.board outerPairs (v.c₁/(7/100)) (v.c₂/(7/100))

def desk (P : Route) :=
  assemble Native.table (lowPairs.map (Pole.Native.entry true))
    (outerPairs.map (Pole.Native.entry false)) (v.c₁/(7/100)) (v.c₂/(7/100))
    Pole.tariff Wing.capacity v.baseFrame v.books (corridors P)

def check (P : Route) (n m : ℕ) (z : Values) :=
  usable P && (v.desk P).valid n m z

theorem desk_eq (P : Route) :
    v.desk P = boardDesk v.kernel v.baseFrame v.books P := by
  simp only [desk,assemble,Native.stash_eq,boardDesk,kernel,Cap.FastCheck.board]

theorem setup {T : Tilt} (hc : T.c ∈ Icc (v.c₁:ℝ) v.c₂)
    (ht : T.t ∈ Icc (v.t₁:ℝ) v.t₂) : Setup v.baseFrame T := by
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · change (TinyNative.Cap.envelope _ _).interval.Holds _
    rw [Cap.FastCheck.bound_eq]
    exact Cap.envelope_ok hc
  change (TinyNative.Cap.envelope _ _).interval.Holds _
  rw [Cap.FastCheck.bound_eq]
  exact Cap.envelope_ok ht

theorem prepared {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) (hi : v.pole = true ↔ 99/100 ≤ t) :
    Prepared v.books (Scenario.outer hp ht hq) := by
  refine ⟨?_,rfl,?_⟩
  · change Native.book (if v.pole then Records.polar else Records.low) =
      Native.book (Source.first t).data
    rw [Source.first]
    by_cases e : v.pole = true
    · rw [if_pos e,if_pos (hi.mp e)]; rfl
    rw [if_neg e,if_neg (mt hi.mpr e)]; rfl
  change (TinyNative.encode (100/7)).interval.Holds (7/100:ℝ)⁻¹
  rw [Native.coefficient_eq,show (7/100:ℝ)⁻¹ = ((100/7:ℚ):ℝ) by norm_num]
  exact Fixed.Series.coefficient_ok _

end Range

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

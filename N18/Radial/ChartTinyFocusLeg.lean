import N18.Radial.ChartTinyStarRadius
import N18.Radial.ChartTinyScenario

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

/-- A secondary ring and a choice of the sign used to fold the
unperturbed meridian. The primary ring needs no moving root. -/
structure Leg where
  ring : Ring
  e : Bool
  deriving DecidableEq

def partners := Ring.all.filter fun B => decide ((B.C.straight,B.b) ≠ (true,true))

def removed (T : Tilt) := {x : Table | ∃ B ∈ Ring.all,
  (B.C.straight,B.b) ≠ (true,true) ∧ x = tag B.C.straight B.b x.1.1 ∧
  B.y T x.1.1 ∈ Icc (0:ℝ) B.span ∧ B.y T x.1.1 + T.offset B.C x.1.1 B.b ≤ 0}

theorem removed_other {T : Tilt} {x : Table} (h : x ∈ removed T) : ¬ primary x := by
  obtain ⟨B,_,hs,hx,_⟩ := h
  rw [hx]
  exact hs

namespace Leg

def all := partners.flatMap fun B => [Leg.mk B true, Leg.mk B false]

theorem mem_iff (L : Leg) : L ∈ all ↔
    L.ring ∈ Ring.all ∧ (L.ring.C.straight,L.ring.b) ≠ (true,true) := by
  rcases L with ⟨B,e⟩
  cases e <;> simp [all,partners] <;> cases B.C.straight <;> simp

variable (L : Leg)

def choice :=
  let b := if L.ring.pos then L.ring.C.direction L.ring.b else !(L.ring.C.direction L.ring.b)
  if L.e then b else !b

def live (T : Tilt) := {x : Table | x = tag L.ring.C.straight L.ring.b x.1.1 ∧
  L.ring.y T x.1.1 ∈ Icc (0:ℝ) L.ring.span ∧ T.e x.1.1 = sign L.e ∧
  0 < L.ring.y T x.1.1 + T.offset L.ring.C x.1.1 L.ring.b}

theorem cover {T : Tilt} {x : Table} (hn : ¬primary x) (hx : x ∉ removed T) :
    ∃ L ∈ all, x ∈ L.live T := by
  obtain ⟨B,hB,e,hy⟩ := Ring.cover T x
  have ho : (B.C.straight,B.b) ≠ (true,true) := by
    rw [e] at hn
    exact hn
  have hs : ∃ b : Bool, T.e x.1.1 = sign b := by
    rcases sq_eq_one_iff.mp (T.e_sq x.1.1) with hp|hp
    · exact ⟨true,hp⟩
    exact ⟨false,hp⟩
  obtain ⟨b,hb⟩ := hs
  exact ⟨⟨B,b⟩,(mem_iff _).mpr ⟨hB,ho⟩,e,hy,hb,
    lt_of_not_ge (fun h => hx ⟨B,hB,ho,e,hy,h⟩)⟩

end Leg

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

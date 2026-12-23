import N18.Majority.Hemispheres

/-!
# Bob's answer to a single offered table

Each of the side labels stores the longitude of one low point. Its
height determines the offset needed to reconstruct the whole triple.
-/
noncomputable section
namespace N18.Majority
open Real

namespace Offered

def low (B : BeamForm) (x θ : ℝ) := !(beamAnswer B (zLow x) θ)
def high (B : BeamForm) (x θ : ℝ) := !(beamAnswer B (zHigh x) θ)

def readTable (B : BeamForm) (x χ θ : ℝ) : Face → Bool
  | .north => beamAnswer B x θ
  | .partner .lower => low B x θ
  | .partner .upper => high B x θ
  | .partner .center => maj (low B x (θ-χ)) (low B x (θ+χ)) (high B x θ)
  | .partner .side => maj (!(low B x (θ-χ-χ))) (low B x θ) (high B x (θ-χ))
  | .twin => maj (!(low B x (θ+χ+χ))) (high B x (θ+χ)) (low B x θ)
  | .partner .top => maj (!(high B x θ)) (low B x (θ-χ)) (low B x (θ+χ))

theorem beam_add (v : Direction) (x θ δ : ℝ) :
    beamAnswer (bobForm v 0) x (θ+δ) = beamAnswer (bobForm v δ) x θ := by
  have h : (bobForm v 0).val x (θ+δ) = (bobForm v δ).val x θ := by
    simp only [bobForm,BeamForm.val,cos_zero,sin_zero,sin_add,cos_add]
    ring
  simp only [beamAnswer,h]

theorem beam_neg (B : BeamForm) (x θ : ℝ) :
    beamAnswer B x (-θ) = beamAnswer B.flipped x θ := by
  have h : B.val x (-θ) = B.flipped.val x θ := by
    simp only [BeamForm.flipped,BeamForm.val,sin_neg,cos_neg]
    ring
  simp only [beamAnswer,h]

theorem read_add (v : Direction) (x χ θ δ : ℝ) (k : Face) :
    readTable (bobForm v 0) x χ (θ+δ) k = readTable (bobForm v δ) x χ θ k := by
  have s (r : ℝ) : r+δ-χ = r-χ+δ := by ring
  have t (r : ℝ) : r+δ+χ = r+χ+δ := by ring
  cases k with
  | partner j => cases j <;> simp only [readTable,low,high,s,t,beam_add]
  | _ => simp only [readTable,low,high,t,beam_add]

theorem maj_swap (a b c : Bool) : maj a b c = maj a c b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem read_mirror (B : BeamForm) (x χ θ : ℝ) (k : Face) :
    readTable B x χ (-θ) k.mirror = readTable B.flipped x χ θ k := by
  have s (r : ℝ) : -r-χ = -(r+χ) := by ring
  have t (r : ℝ) : -r+χ = -(r-χ) := by ring
  cases k with
  | north => exact beam_neg B x θ
  | twin =>
    simp only [Face.mirror,readTable,low,high,s,beam_neg]
    exact maj_swap ..
  | partner j =>
    cases j <;> simp only [Face.mirror,readTable,low,high,s,t,beam_neg]
    · rw [maj_symm,maj_swap,← maj_symm]
    · exact maj_swap ..
    · exact maj_swap ..

end Offered

namespace Design
open Offered
variable {m n : ℕ} (a : Design m n)

def offsetAt (x : ℝ) := if h : 0 ≤ x ∧ x < 1 then (a.slice h).angle else 0

def answer (p : Token) (v : Direction) :=
  readTable (bobForm v 0) p.2.1 (a.offsetAt p.2.1) p.2.2 p.1

theorem answer_periodic (v : Direction) (k : Face) (x : ℝ) :
    Function.Periodic (fun θ => a.answer (k,x,θ) v) (2*π) := by
  intro θ
  have e : bobForm v (2*π) = bobForm v 0 := by simp [bobForm]
  simp only [answer,read_add,e]

def responseTest (B : BeamForm) (β : Bool) (p : Token) :=
  hit (readTable B p.2.1 (a.offsetAt p.2.1) p.2.2 p.1) β

theorem response_turn (v : Direction) (δ : ℝ) (β : Bool) :
    (fun p => hit (a.answer (rotateLabel δ p) v) β) = a.responseTest (bobForm v δ) β := by
  funext p
  simp only [answer,rotateLabel,turn,read_add,responseTest]

theorem response_mirror (B : BeamForm) (β : Bool) :
    mirrorTest (a.responseTest B β) = a.responseTest B.flipped β := by
  funext p
  simp only [mirrorTest,reflectLabel,invert,responseTest,read_mirror]

theorem response_dot {x : ℝ} (h : 0 ≤ x ∧ x < 1) (B : BeamForm) (β : Bool)
    (θ : ℝ) (w : Weights) :
    w.dot (places (a.responseTest B β) x (a.slice h).angle θ) =
    w.response (low B x (θ-(a.slice h).angle)) (low B x (θ+(a.slice h).angle))
      (high B x θ) β := by
  simp only [Weights.dot,Weights.response,places,responseTest,readTable,
    offsetAt,dif_pos h,add_sub_cancel_right,sub_add_cancel]

#print axioms answer_periodic
#print axioms response_dot
end Design
end N18.Majority

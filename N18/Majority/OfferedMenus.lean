import N18.Majority.FoldedLaw
import N18.Offers

/-!
# From a pair of table offers to a one-bit simulation

For each finite menu Bob only needs the vector of answers on that menu.
The projection to this finite set of labels uses linearity and finite sums.
The law of the offered pair is common to all of Alice's directions.
-/
noncomputable section
namespace N18.Majority
open scoped Classical

structure Protocol (p : ℝ) where
  pair : Functional Proposal
  reply : Token → Direction → Bool
  mass : Direction → Bool → Functional Token
  positive : Nonnegative pair
  norm : pair (fun _ => 1) = 1
  periodic : ∀ v k x, Function.Periodic (fun θ => reply (k,x,θ) v) (2*Real.pi)
  pos : ∀ u α (f : Token → ℝ), UnitRange f → 0 ≤ mass u α f
  one : ∀ u, mass u true (fun _ => 1) + mass u false (fun _ => 1) = 1
  forced : ∀ u (f : Token → ℝ), Regular f →
    pair (rectangleTest f) ≤ mass u true f + mass u false f
  law : ∀ u v α β, mass u α (fun k => hit (reply k v) β) = born p u v α β

namespace Protocol

section Finite
variable {X K : Type} (T : Functional X) (read : X → K)

def atom (k : K) (x : X) : ℝ := if read x = k then 1 else 0

theorem atom_range (k : K) : UnitRange (atom read k) := by
  intro x
  unfold atom
  split <;> simp

def push (k : K) := T (atom read k)

variable [Fintype K]

theorem push_sum (g : K → ℝ) :
    ∑ k, push T read k * g k = T (fun x => g (read x)) := by
  have h : (∑ k, g k • atom read k) = fun x => g (read x) := by
    funext x
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom,mul_ite]
  rw [← h,map_sum]
  exact Fintype.sum_congr _ _ (fun k => by rw [map_smul,smul_eq_mul,mul_comm];rfl)

theorem push_total : ∑ k, push T read k = T (fun _ => 1) := by
  simpa only [mul_one] using push_sum T read (fun _ => 1)

def flag (B : Set K) (k : K) : ℝ := if k ∈ B then 1 else 0

theorem push_subset (B : Set K) :
    ∑ k, B.indicator (push T read) k = T (fun x => flag B (read x)) := by
  rw [← push_sum]
  refine Fintype.sum_congr _ _ fun k => ?_
  by_cases h : k ∈ B <;> simp [flag,h]

end Finite

variable {p : ℝ} (P : Protocol p) (ys : Finset Direction)

abbrev Label (ys : Finset Direction) := ↥ys → Bool
abbrev Seed (ys : Finset Direction) := Label ys × Label ys

def answers (t : Token) : Label ys := fun v => P.reply t v.val

def lookup (k : Label ys) (v : Direction) := if h : v ∈ ys then k ⟨v,h⟩ else false

theorem lookup_answers {v : Direction} (hv : v ∈ ys) (t : Token) :
    lookup ys (P.answers ys t) v = P.reply t v := by simp [answers,lookup,hv]

def projectPair (r : Proposal) : Seed ys := (P.answers ys r.1,P.answers ys r.2)

def projectMark (r : Token × Bool) : Label ys × Bool := (P.answers ys r.1,r.2)

def offered (r : Seed ys) (m : Bool) : Label ys := if m then r.1 else r.2

def marked (u : Direction) : Functional (Token × Bool) :=
  imageOf (P.mass u true) (fun t => (t,true)) +
  imageOf (P.mass u false) (fun t => (t,false))

theorem marked_eq (u : Direction) (f : Token × Bool → ℝ) :
    P.marked u f = P.mass u true (fun t => f (t,true)) +
      P.mass u false (fun t => f (t,false)) := rfl

theorem marked_pos (u : Direction) {f : Token × Bool → ℝ} (hf : UnitRange f) :
    0 ≤ P.marked u f :=
  add_nonneg (P.pos u true _ (fun t => hf (t,true))) (P.pos u false _ (fun t => hf (t,false)))

theorem regular_flag (A : Set (Label ys)) :
    Regular (fun t => flag A (P.answers ys t)) := by
  constructor
  · intro t
    by_cases h : P.answers ys t ∈ A <;> simp [flag,h]
  · intro k x θ
    exact congrArg (flag A) (show P.answers ys (k,x,θ+2*Real.pi) = P.answers ys (k,x,θ)
      from funext (fun v => P.periodic v.val k x θ))

theorem both_offered (A : Set (Label ys)) :
    (∑ j, {r | ∀ m, offered ys r m ∈ A}.indicator (push P.pair (P.projectPair ys)) j) =
    P.pair (rectangleTest (fun t => flag A (P.answers ys t))) := by
  rw [push_subset]
  apply congrArg P.pair
  funext r
  by_cases a : P.answers ys r.1 ∈ A <;> by_cases b : P.answers ys r.2 ∈ A <;>
    simp [flag,Bool.forall_bool,offered,projectPair,rectangleTest,a,b]

theorem projected_cut (u : Direction) (A : Set (Label ys)) :
    (∑ j, {r | ∀ m, offered ys r m ∈ A}.indicator (push P.pair (P.projectPair ys)) j) ≤
    ∑ i, {i : Label ys × Bool | i.1 ∈ A}.indicator
      (push (P.marked u) (P.projectMark ys)) i := by
  rw [P.both_offered,push_subset,P.marked_eq]
  exact P.forced u _ (P.regular_flag ys A)

theorem projected_law (u v : Direction) (hv : v ∈ ys) (α β : Bool) :
    (∑ i, push (P.marked u) (P.projectMark ys) i *
       (if (i.2,lookup ys i.1 v) = (α,β) then 1 else 0)) = born p u v α β := by
  rw [push_sum,P.marked_eq,← P.law]
  have zero (a : Bool) : P.mass u a (fun _ => 0) = 0 := map_zero (P.mass u a)
  cases α <;> simp [projectMark,P.lookup_answers ys hv,hit,zero]

include P

/-- Every finite pair of menus has common offers and the prescribed joint responses. -/
theorem finite (xs : Finset Direction) : Nonempty (Offers p xs ys) := by
  refine ⟨{
    K := Label ys
    I := Seed ys
    prob := push P.pair (P.projectPair ys)
    nonneg := fun j => P.positive _ (atom_range _ j).limited (fun x => (atom_range _ j x).1)
    norm := (push_total P.pair _).trans P.norm
    offer := offered ys
    reply := lookup ys
    mass := fun u => push (P.marked u) (P.projectMark ys)
    pos := fun u _ i => P.marked_pos u (atom_range _ i)
    one := fun u _ => (push_total (P.marked u) _).trans (P.one u)
    forced := fun u _ A => P.projected_cut ys u A
    law := fun u _ v hv α β => P.projected_law ys u v hv α β
  }⟩

theorem oneBit : OneBit p := of_offers (fun xs ys => P.finite ys xs)

#print axioms oneBit

end Protocol
end N18.Majority

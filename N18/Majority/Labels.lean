import N18.Majority.Densities

/-! # Offered labels, with the two one-flip side labels interchanged by reflection -/
noncomputable section
namespace N18.Majority
open Real

inductive Face where
  | north
  | partner (k : Family)
  | twin
deriving DecidableEq

def Face.mirror : Face → Face
  | .partner .side => .twin
  | .twin => .partner .side
  | k => k

@[simp] theorem Face.twice (j : Face) : j.mirror.mirror = j := by
  cases j with
  | partner k => cases k <;> rfl
  | _ => rfl

theorem Face.plain {k : Family} (h : k.full = false) :
    (Face.partner k).mirror = Face.partner k := by
  cases k <;> first | rfl | contradiction

abbrev Token := Face × Site
abbrev Proposal := Token × Token
def rotateLabel (δ : ℝ) (p : Token) : Token := (p.1,turn δ p.2)
def reflectLabel (p : Token) : Token := (p.1.mirror,invert p.2)
def turnBoth (δ : ℝ) (p : Proposal) := (rotateLabel δ p.1,rotateLabel δ p.2)
def reflectBoth (p : Proposal) := (reflectLabel p.1,reflectLabel p.2)

@[simp] theorem reflect_twice (p : Token) : reflectLabel (reflectLabel p) = p := by
  simp only [reflectLabel,Face.twice,invert,neg_neg,Prod.mk.eta]

def labelPair (k : Face) (r : Couple) : Proposal := ((.north,r.1),(k,r.2))

theorem label_turn (k : Face) (δ : ℝ) (r : Couple) :
    turnBoth δ (labelPair k r) = labelPair k (both (turn δ) r) := rfl

theorem label_refl (k : Face) (r : Couple) :
    reflectBoth (labelPair k r) = labelPair k.mirror (both invert r) := rfl

structure Regular (f : Token → ℝ) : Prop where
  range : UnitRange f
  periodic : ∀ k x, Function.Periodic (fun θ => f (k,x,θ)) (2*π)

def EvenLabel (f : Token → ℝ) := ∀ p, f (reflectLabel p) = f p
def rectangleTest (f : Token → ℝ) (p : Proposal) := f p.1*f p.2
def onFace (f : Token → ℝ) (k : Face) : Test := fun x θ => f (k,x,θ)
def outsideOf (f : Token → ℝ) : Selection :=
  ⟨complement (onFace f .north),fun k => complement (onFace f (.partner k))⟩

theorem Regular.admits {f : Token → ℝ} (h : Regular f) (e : EvenLabel f) :
    (outsideOf f).Ok := by
  constructor
  · apply Admits.complement
    exact ⟨fun _ _ => h.range _,h.periodic _,fun _ x θ => e (.north,x,θ)⟩
  · intro k
    apply Admits.complement
    refine ⟨fun _ _ => h.range _,h.periodic _,fun l x θ => ?_⟩
    have r := e (.partner k,x,θ)
    rw [reflectLabel,Face.plain l] at r
    exact r

theorem complement_twice (f : Test) : complement (complement f) = f := by
  funext x y
  simp [complement]

theorem regular_one : Regular (fun _ => 1) :=
  ⟨fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ _ => rfl⟩

#print axioms Regular.admits
end N18.Majority

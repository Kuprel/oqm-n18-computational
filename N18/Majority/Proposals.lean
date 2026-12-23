import N18.Majority.Labels

/-! # A joint law on the full set of labels, before quotienting by reflection -/
noncomputable section
namespace N18.Majority
open Harmonic (total total_mul_left total_add total_nonneg total_eq Mix)

variable {α β : Type} {g : Spec} {b : Budget} {L M : ProfileAt}

def totalF (l : List α) (p : α → Functional β) : Functional β where
  toFun f := total l fun x => p x f
  map_add' f k := by simp only [map_add,total_add]
  map_smul' c f := by simp only [map_smul,smul_eq_mul,RingHom.id_apply,total_mul_left]

theorem totalF_eq (l : List α) (p : α → Functional β) (f : β → ℝ) :
    totalF l p f = total l (fun x => p x f) := rfl

def offerBlock (v : Model) (s : Bool) (L M : ProfileAt) (k : Face) :=
  imageOf (density v s L M) (labelPair k)

theorem offerBlock_pos (v : Model) (s : Bool) (h : ProfileOk L) (k : ProfileOk M) (j : Face) :
    Nonnegative (offerBlock v s L M j) := (density_pos v s h k).image _

theorem offerBlock_reflect (v : Model) (s : Bool) (L M : ProfileAt) (k : Face)
    (f : Proposal → ℝ) :
    offerBlock v s L M k (fun r => f (reflectBoth r)) = offerBlock v s L M k.mirror f :=
  density_invert v s L M (fun p => f (labelPair k.mirror p))

theorem offerBlock_turn (v : Model) (s : Bool) (h : ProfileOk L) (k : ProfileOk M)
    (j : Face) {f : Proposal → ℝ} (hf : Limited f) (δ : ℝ) :
    offerBlock v s L M j (fun r => f (turnBoth δ r)) = offerBlock v s L M j f :=
  density_turn v s h k (hf.pre (labelPair j)) δ

def offersN (g : Spec) (v : Model) := offerBlock v false (postsN g) (postsN g) .north

def offersF (g : Spec) (v : Model) (k : Family) (j : Face) :=
  offerBlock v true (postsN g) (postsF g k) j

def offers (g : Spec) (v : Model) : Functional Proposal :=
  offersN g v + totalF families (fun k =>
    (k.weight/2) • (offersF g v k (Face.partner k) + offersF g v k (Face.partner k).mirror))

theorem offers_eq (g : Spec) (v : Model) (f : Proposal → ℝ) :
    offers g v f = offersN g v f + total families (fun k =>
      k.weight/2 * (offersF g v k (Face.partner k) f + offersF g v k (Face.partner k).mirror f)) := rfl

theorem Family.weight_nn (k : Family) : 0 ≤ k.weight := by cases k <;> norm_num [weight]

theorem offers_pos (a : Routes b g) (v : Model) : Nonnegative (offers g v) := by
  intro f hf hp
  rw [offers_eq]
  refine add_nonneg (offerBlock_pos v false a.postsN_ok a.postsN_ok _ f hf hp)
    (total_nonneg _ fun k _ => ?_)
  have h (j : Face) := offerBlock_pos v true a.postsN_ok (a.postsF_ok k) j f hf hp
  exact mul_nonneg (div_nonneg k.weight_nn (by norm_num)) (add_nonneg (h _) (h _))

theorem offers_reflect (g : Spec) (v : Model) (f : Proposal → ℝ) :
    offers g v (fun r => f (reflectBoth r)) = offers g v f := by
  simp only [offers_eq,offersN,offersF,offerBlock_reflect,Face.twice]
  refine congrArg₂ (·+·) rfl (total_eq _ fun k _ => ?_)
  rw [add_comm]

theorem offers_turn (a : Routes b g) (v : Model) {f : Proposal → ℝ} (hf : Limited f) (δ : ℝ) :
    offers g v (fun r => f (turnBoth δ r)) = offers g v f := by
  rw [offers_eq,offers_eq]
  refine congrArg₂ (·+·) (offerBlock_turn v false a.postsN_ok a.postsN_ok _ hf δ)
    (total_eq _ fun k _ => ?_)
  simp only [offersF,offerBlock_turn v true a.postsN_ok (a.postsF_ok k) _ hf δ]

namespace Corridor
variable {m n : ℕ} {a : Design m n} {c s : ℝ} (o : Corridor a c s)

def jointLaw : Functional Proposal := o.mix.u.a • offers a.g o.l.law + o.mix.u.b • offers a.g o.r.law

theorem jointLaw_eq (f : Proposal → ℝ) :
    o.jointLaw f = o.mix.u.avg (offers a.g o.l.law f) (offers a.g o.r.law f) := rfl

theorem positive : Nonnegative o.jointLaw :=
  fun _ h k => o.mix.u.lower (offers_pos a.routes _ _ h k) (offers_pos a.routes _ _ h k)

theorem reflect (f : Proposal → ℝ) : o.jointLaw (fun r => f (reflectBoth r)) = o.jointLaw f := by
  simp only [jointLaw_eq,offers_reflect]

theorem shift {f : Proposal → ℝ} (hf : Limited f) (δ : ℝ) :
    o.jointLaw (fun r => f (turnBoth δ r)) = o.jointLaw f := by
  simp only [jointLaw_eq,offers_turn a.routes _ hf]

#print axioms positive
#print axioms shift
end Corridor
end N18.Majority

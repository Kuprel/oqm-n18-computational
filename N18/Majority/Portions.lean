import N18.Majority.Control
import N18.Harmonic.Corners

/-! # Joining adjacent blocks of checked tilts -/
noncomputable section
namespace N18.Majority
open Harmonic (Dir Tilt extended extended_mem)

def ProvenAt (v : Vertex) (g : Spec) (fees : String) (t : Tilt) (k : ℕ) :=
  ∃ hs : Witness, accept v g t hs = true ∧ hs.tag = Packet.quoteAt fees.toUTF8 k

def Portion (v : Vertex) (g : Spec) (fees : String) (l r : ℕ) (rule : Taper := fixedTaper) :=
  ∀ k, l ≤ k → k < r → ∀ t : Tilt, g.tilts[k]? = some t →
    ProvenAt (v.atTilt rule k) g fees t k

def EveryTilt (v : Vertex) (g : Spec) (fees : String) (rule : Taper := fixedTaper) :=
  ∀ d ∈ extended g.tilts, ProvenAt (v.atTilt rule d.idx) g fees d.pt d.idx

variable {v : Vertex} {g : Spec} {fees src : String} {l r t len : ℕ}

private theorem checked_piece {α : Type} (a : List (α × ℕ)) (f : α → ℕ → Bool)
    {x : α} {n : ℕ} (h : a.all (fun z => f z.1 z.2) = true) (h' : (x,n) ∈ a) :
    f x n = true := List.all_eq_true.mp h _ h'

private theorem witness_tag (f b : ByteArray) (l k : ℕ) :
    (Packet.witness f b l k).tag = Packet.quoteAt f (l+k) := rfl

theorem checked_portion (h : Packet.checkRows v g fees src l len = true) :
    Portion v g fees l (l+len) := by
  intro k hl hr p hp
  have q : (p,k-l) ∈ ((g.tilts.drop l).take len).zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?,List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, Nat.add_sub_of_le hl]
    exact hp
  refine ⟨_,checked_piece _ (fun z j => accept v g z (Packet.witness fees.toUTF8 src.toUTF8 l j)) h q,?_⟩
  rw [witness_tag,Nat.add_sub_of_le hl]

variable {rule : Taper}

theorem checked_tapered (h : Packet.checkTapered rule v g fees src l len = true) :
    Portion v g fees l (l+len) rule := by
  intro k hl hr p hp
  have q : (p,k-l) ∈ ((g.tilts.drop l).take len).zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?,List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, Nat.add_sub_of_le hl]
    exact hp
  have hv := checked_piece _ (fun z j =>
    accept (v.atTilt rule (l+j)) g z (Packet.witness fees.toUTF8 src.toUTF8 l j)) h q
  rw [Nat.add_sub_of_le hl] at hv
  refine ⟨_,hv,?_⟩
  rw [witness_tag,Nat.add_sub_of_le hl]

theorem Portion.join (a : Portion v g fees l r rule) (b : Portion v g fees r t rule) :
    Portion v g fees l t rule := by
  intro k hk hu
  rcases lt_or_ge k r with h|h
  · exact a k hk h
  · exact b k h hu

theorem dir_index {d : Dir} (hd : d ∈ extended g.tilts) : d.idx < g.tilts.length :=
  List.snd_lt_of_mem_zipIdx (extended_mem hd)

theorem Portion.done (a : Portion v g fees 0 r rule) (b : g.tilts.length ≤ r) :
    EveryTilt v g fees rule := by
  intro d hd
  exact a d.idx (Nat.zero_le _) ((dir_index hd).trans_le b) d.pt
    (List.mk_mem_zipIdx_iff_getElem?.mp (extended_mem hd))

structure Certified (g : Spec) (v : Vertex) (f : String) (r : Taper) : Prop where
  accurate : Accurate v.law
  calibrated : Calibrated g v
  zero : feeZero g f = true
  rows : EveryTilt v g f r

namespace Design
variable {m n : ℕ} [NeZero m] [NeZero n] (a : Design m n)

def cost (v : Vertex) (d : Dir) (u : Selection) :=
  due (a.listN v d u) + due (a.listF v d u)
def price (fees : String) (d : Dir) (u : Selection) :=
  pairing (mark (Fence.prices fees.toUTF8 d)) (a.inN u)
def confined (v : Vertex) (u : Selection) :=
  main v.law (a.inN u) (a.inF u)
def threshold (u : Selection) := pairing rho (a.inN u)

theorem at_checked {d : Dir} {u : Selection} (h : Certified a.g v fees a.rule)
    (hd : d ∈ extended a.g.tilts) (hu : u.Ok) :
    Control (prob a.g.delta) (a.threshold u) (a.confined v u)
      (a.price fees d u) (a.cost v d u) := by
  obtain ⟨w,hw,he⟩ := h.rows d hd
  have hv := h.accurate.sane
  have ht := (inclined (List.all_eq_true.mp a.routes.incl d hd)).1
  have hz (i : Place) (hi : i ∉ billed) : mark w.tag i = 0 := by
    rw [he]
    exact unpaid_fee h.zero (dir_index hd) hi
  have e := control (a.matches_rows hv ht hu) hw h.calibrated.zero hz
    (by rw [a.massN hv ht hu,a.massF hv ht hu];exact h.calibrated.total)
    (by rw [a.massN hv ht hu];exact h.calibrated.reserve)
  have e' : main (v.atTilt a.rule d.idx).law = main v.law := rfl
  rw [e',a.insideN hv ht hu,a.insideF hv ht hu,main_flip,he,frame_pairing,frame_prices] at e
  have eq : pairing rho (flipVec d.flip (a.inN u)) = a.threshold u :=
    pairing_flip d.flip rho (a.inN u)
  rw [eq] at e
  exact e

#print axioms at_checked
end Design
end N18.Majority

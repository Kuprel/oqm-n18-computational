import N18.Radial.ChartFirstInlandMarkProof
import N18.Radial.ChartFirstInlandQueue

namespace N18.Radial.TinyNative.Delta.Quick.Queue

theorem prior_trans (a b c : Quote) (ab : prior a b) (bc : prior b c) : prior a c :=
  decide_eq_true ((of_decide_eq_true bc : c.1 ≤ b.1).trans (of_decide_eq_true ab))

theorem prior_total (a b : Quote) : prior a b || prior b a := by
  simp only [prior,Bool.or_eq_true,decide_eq_true_eq]
  exact le_total b.1 a.1

def splice (a : Quote) : Order → Order
  | [] => [a]
  | b::bs => if prior a b then a::b::bs else b::splice a bs

theorem splice_eq (a : Quote) (p q : Order) (hp : ∀ b ∈ p, !prior a b)
    (hq : ∀ b ∈ q, prior a b) :
    splice a (p++q) = p++a::q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons b bs => simp [splice,hq b (by simp)]
  | cons b bs ih =>
    have h : prior a b = false := by simpa using hp b (by simp)
    have g : ∀ c ∈ bs, !prior a c := fun c hc => hp c (by simp [hc])
    simp [splice,h,ih g]

theorem sorted_cons (a : Quote) (xs : Order) :
    (a::xs).mergeSort prior = splice a (xs.mergeSort prior) := by
  obtain ⟨p,q,he,ht,hp⟩ := List.mergeSort_cons prior_trans prior_total a xs
  have v := List.pairwise_mergeSort prior_trans prior_total (a::xs)
  rw [he,List.pairwise_append] at v
  rw [he,ht,splice_eq a p q hp (List.pairwise_cons.mp v.2.1).1]

theorem filter_splice (f : Quote → Bool) (a : Quote) (xs : Order) (h : xs.Pairwise (fun u v => prior u v = true)) :
    (splice a xs).filter f =
      if f a then splice a (xs.filter f) else xs.filter f := by
  induction xs with
  | nil => simp [splice,List.filter_cons]
  | cons b bs ih =>
    by_cases g : prior a b = true
    · have e : ∀ c ∈ ((b::bs).filter f), prior a c := by
        intro c hc
        rcases List.mem_cons.mp (List.mem_filter.mp hc).1 with rfl|u
        · exact g
        exact prior_trans _ _ _ g ((List.pairwise_cons.mp h).1 c u)
      have v := splice_eq a [] ((b::bs).filter f) (by simp) e
      simp only [List.nil_append] at v
      rw [splice,if_pos g,v,List.filter_cons]
    · have e := ih h.tail
      cases ha : f a <;> cases hb : f b <;> simp [ha,hb,splice,g] at e ⊢ <;> exact e

theorem filter_sorted (f : Quote → Bool) (xs : Order) :
    (xs.mergeSort prior).filter f = (xs.filter f).mergeSort prior := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [sorted_cons,filter_splice _ _ _ (List.pairwise_mergeSort prior_trans prior_total _),ih]
    cases ha : f a <;> simp [ha,sorted_cons]

end N18.Radial.TinyNative.Delta.Quick.Queue

import N18.Harmonic.Fee

/-!
# Soundness of the small-cut verifier

This proves the two-maxima inequality on each tilt, including both
values of the second sign when that harmonic vanishes.
-/
noncomputable section
namespace N18.Harmonic
open Tiny

def invoice (g : Grid) (l : Law) (t : Tilt) (s : Bool) (v : Ix → ℝ) :=
  expect g (fun z r => bill (beam l t z) s v z r)

def certifiedSmall (l : Law) (g : Grid) (δ : ℝ) (t : Tilt) (b : Ix → ℝ) : Prop :=
  ∀ i, 0 < reserve i →
    invoice g l t false (bid l δ b i false) +
      invoice g l t true (bid l δ b i true) ≤ 1 + (δ/rho i) * b i

theorem test_sound {q : Curve} {l : Law} {g : Grid} {δ : ℕ} {w : Offer}
    {i : Ix} (hi : 0 < reserve i) (hn : 0 < g.lon.length)
    (hc : ∀ r ∈ g.lon, q.check r = true) {t : Tilt} {a : Tree}
    (ht : a.Valid) (hr : a.rays = g.lon)
    (ok : test q l δ g.lon.length w (g.lat.map (cell l t a)) i = true) :
    invoice g l t false (bid l (prob δ) (mark w) i false) +
      invoice g l t true (bid l (prob δ) (mark w) i true) ≤
      1 + (prob δ/rho i) * mark w i := by
  simp only [test,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have h := ok.resolve_left hi.ne'
  rw [row_eq _ _ _ _ _ _ _ ht hr] at h
  apply le_of_mul_le_mul_left _ (rowScale_pos hi hn)
  rw [← ceiling_real _ _ hi,invoice,invoice,← expect_add]
  refine le_trans ?_ (Int.cast_le.mpr h)
  apply scale_expect g i hn
  intro z _ r hy
  exact scaled_full _ _ _ _ hi _ _ (hc _ hy)

def firstSign (i : Ix) : Ix := (i.1, i.2.1, false)

theorem same_data {l : Law} {w : Offer} (hs : sameSigns l w = true)
    (i : Ix) : mark w (firstSign i) = mark w i ∧
      ∀ s, l.full s (firstSign i) = l.full s i := by
  have h := List.all_eq_true.mp hs i.1 (List.mem_finRange _)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hw,he⟩ := h
  constructor
  · by_cases h : i.2.1 = true <;> simp [mark,corner,firstSign,hw,h]
  intro s
  funext j
  have e := List.all_eq_true.mp he j.1 (List.mem_finRange _)
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  by_cases h : i.2.1 = j.2.1 <;> cases s <;>
    simp [Law.full,coeff,augmented,Law.mat,firstSign,rho,reserve,e.1,e.2,h]

theorem low_sound {q : Curve} {l : Law} {g : Grid} {δ : ℕ} {w : Offer} {t : Tilt}
    (hn : 0 < g.lon.length) (hc : ∀ r ∈ g.lon, q.check r = true)
    (ok : low q l g δ t w (create g.lon) = true) :
    certifiedSmall l g (prob δ) t (mark w) := by
  obtain ⟨ht,hr⟩ := create_ok hn
  intro i hi
  unfold low at ok
  by_cases e : sameSigns l w = true
  · rw [if_pos e] at ok
    have hm : firstSign i ∈ narrow := by
      refine List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,?_⟩
      simp only [firstSign]
      cases i.2.1 <;> simp
    have h := test_sound (i := firstSign i) (t := t) hi hn hc ht hr
      (List.all_eq_true.mp ok _ hm)
    obtain ⟨p,a⟩ := same_data e i
    have r : rho (firstSign i) = rho i := rfl
    have e' (s : Bool) : bid l (prob δ) (mark w) (firstSign i) s =
        bid l (prob δ) (mark w) i s := by
      funext j
      simp only [bid,a,r]
    simpa only [e',r,p] using h
  · rw [if_neg e] at ok
    exact test_sound hi hn hc ht hr (indices_all ok i)

#print axioms low_sound
end N18.Harmonic

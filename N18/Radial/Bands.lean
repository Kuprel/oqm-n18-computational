import N18.Radial.DemandChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

/-- Heights are in millionths. Certify angular distances using the
dot product of the directions of the two endpoints. -/
def angle (i : ℕ) : ℝ := arcsin (i / 1000000 : ℝ)

def close (a b : ℕ) : Bool :=
  decide (a ≤ b ∧ b ≤ 1000000 ∧ (999320000000 - a*b)^2 ≤
    (1000000000000 - a^2)*(1000000000000 - b^2))

theorem close_spec {a b : ℕ} (h : close a b = true) :
    angle a ≤ angle b ∧ angle b - angle a ≤ 37/1000 := by
  unfold close at h
  obtain ⟨hab,hb,hs⟩ := of_decide_eq_true h
  have ha := hab.trans hb
  have h0 : (a:ℝ) ≤ 1000000 := by exact_mod_cast ha
  have h1 : (b:ℝ) ≤ 1000000 := by exact_mod_cast hb
  have h2 : (a:ℝ) ≤ b := by exact_mod_cast hab
  have h3 : a^2 ≤ 1000000000000 := Nat.pow_le_pow_left ha 2
  have h4 : b^2 ≤ 1000000000000 := Nat.pow_le_pow_left hb 2
  let x : ℝ := a/1000000
  let y : ℝ := b/1000000
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨by unfold x; positivity,by unfold x; linarith⟩
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by unfold y; positivity,by unfold y; linarith⟩
  have hxy : x ≤ y := by unfold x y; linarith
  refine ⟨arcsin_le_arcsin hxy,?_⟩
  have hg : 99932/100000 ≤ cos (angle b - angle a) := by
    change (99932:ℝ)/100000 ≤ cos (arcsin y - arcsin x)
    rw [cos_sub,cos_arcsin,cos_arcsin,sin_arcsin (by linarith [hy.1]) hy.2,
      sin_arcsin (by linarith [hx.1]) hx.2]
    by_cases hn : 999320000000 ≤ a*b
    · have hr : (999320000000:ℝ) ≤ a*b := by exact_mod_cast hn
      have ht : (99932:ℝ)/100000 ≤ y*x := by unfold x y; linarith
      exact ht.trans (le_add_of_nonneg_left (by positivity))
    have hn' := le_of_not_ge hn
    have hsq : ((999320000000:ℝ) - a*b)^2 ≤
        (1000000000000 - (a:ℝ)^2)*(1000000000000 - (b:ℝ)^2) := by
      have hnat := Nat.cast_le (α := ℝ) |>.mpr hs
      push_cast [Nat.cast_sub hn', Nat.cast_sub h3, Nat.cast_sub h4] at hnat
      exact hnat
    have ht : ((99932:ℝ)/100000 - y*x)^2 ≤
        (√(1-y^2) * √(1-x^2))^2 := by
      rw [mul_pow,sq_sqrt (by nlinarith [hy.1,hy.2] : 0 ≤ 1-y^2),
        sq_sqrt (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2)]
      unfold x y
      linarith only [hsq]
    have ht' := le_of_sq_le_sq ht (by positivity)
    linarith only [ht']
  have hcos : cos (37/1000) ≤ 99932/100000 := by
    refine (cos_le_one_div_sqrt_sq_add_one (by linarith [pi_gt_three])
      (by linarith [pi_gt_three])).trans ?_
    have he : (0:ℝ) < √((37/1000)^2 + 1) := by positivity
    apply (div_le_iff₀ he).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num
  by_contra! hc
  have hh : angle b - angle a ≤ π := by
    change arcsin y - arcsin x ≤ π
    linarith only [arcsin_le_pi_div_two y,arcsin_nonneg.mpr hx.1,pi_pos]
  exact (cos_lt_cos_of_nonneg_of_le_pi (by norm_num) hh hc).not_ge (hcos.trans hg)

def chain (z a : ℕ) (v : List ℕ) : Bool :=
  v.foldr (fun b next i => close i b && next b) (fun i => decide (i=z)) a

theorem bracket {z : ℕ} {v : List ℕ} {a : ℕ} (hc : chain z a v = true)
    {x : ℝ} (hl : angle a ≤ x) (hr : x ≤ angle z) :
    ∃ l ∈ a::v, ∃ r ∈ a::v, x ∈ Icc (angle l) (angle r) ∧ angle r - angle l ≤ 37/1000 := by
  induction v generalizing a with
  | nil =>
    have ha : a=z := of_decide_eq_true hc
    subst a
    exact ⟨z,by simp,z,by simp,⟨hl,hr⟩,by norm_num⟩
  | cons b v ih =>
    obtain ⟨h,g⟩ := Bool.and_eq_true _ _ |>.mp hc
    rcases le_total x (angle b) with hx|hx
    · exact ⟨a,by simp,b,by simp,⟨hl,hx⟩,(close_spec h).2⟩
    obtain ⟨l,hu,r,hw,hx',hs⟩ := ih g hx
    exact ⟨l,List.mem_cons_of_mem _ hu,r,List.mem_cons_of_mem _ hw,hx',hs⟩

def lowerGrid : List ℕ := [36639,73230,109721,146066,182214,218118,253729,288999,323881,358328,392294,425733,458600,490851,522444,553334,583482,612846,641387,669067,695848,721695,746572,770447,793288,815063,835744,855302,873712,890948,906988,921810,935394,947722,958777,968545,977012,984167,990000]
def upperGrid : List ℕ := [994371,997497,999374,1000000]

theorem lower_spacing : chain 990000 0 lowerGrid = true := by decide +kernel
theorem upper_spacing : chain 1000000 990000 upperGrid = true := by decide +kernel

theorem cell {g : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hc : ∀ y ∈ Icc a b, Support (fun z => g z y) 8 c d)
    (hl : Support (g c) 6 a b) (hr : Support (g d) 6 a b)
    (ha : b-a ≤ 37/1000) (hd : d-c ≤ 3/100)
    (gca : g c a ≤ -1/500) (gcb : g c b ≤ -1/500)
    (gda : g d a ≤ -1/500) (gdb : g d b ≤ -1/500)
    {x y : ℝ} (hx : x ∈ Icc c d) (hy : y ∈ Icc a b) :
    g x y ≤ -293/4000000 := by
  have r := rectangle hc hl hr (by norm_num) (by norm_num) gca gcb gda gdb hx hy
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (hy.1.trans hy.2)) ha 2
  have hh' := pow_le_pow_left₀ (sub_nonneg.mpr (hx.1.trans hx.2)) hd 2
  linarith only [r,hh,hh']

def gridCheck (g : ℝ → ℝ → ℝ) (v : List ℕ) : Prop :=
  ∀ i ∈ v, g 0 (angle i) ≤ -1/500 ∧ g (3/100) (angle i) ≤ -1/500 ∧
    g (3/50) (angle i) ≤ -1/500

def regular (g : ℝ → ℝ → ℝ) (a b : ℕ) : Prop :=
  (∀ y ∈ Icc (angle a) (angle b), Support (fun c => g c y) 8 0 (3/100) ∧
    Support (fun c => g c y) 8 (3/100) (3/50)) ∧
  (∀ l r, angle a ≤ l → l ≤ r → r ≤ angle b →
    Support (g 0) 6 l r ∧ Support (g (3/100)) 6 l r ∧ Support (g (3/50)) 6 l r)

theorem chain_bounds {a z i : ℕ} {v : List ℕ}
    (hc : chain z a v = true) (hi : i ∈ a::v) :
    angle i ∈ Icc (angle a) (angle z) := by
  induction v generalizing a i with
  | nil =>
    have ha : a=z := of_decide_eq_true hc
    simp only [List.mem_singleton] at hi
    simp [hi,ha]
  | cons b v ih =>
    obtain ⟨h,g⟩ := Bool.and_eq_true _ _ |>.mp hc
    have hle := (close_spec h).1
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨le_rfl,hle.trans (ih g (List.mem_cons_self (a := b) (l := v))).2⟩
    · have hx := ih g hi
      exact ⟨hle.trans hx.1,hx.2⟩

theorem on_grid {g : ℝ → ℝ → ℝ} {a z : ℕ} {v : List ℕ}
    (hc : chain z a v = true) (h : regular g a z) (hg : gridCheck g (a::v))
    {c y : ℝ} (hx : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle a) (angle z)) :
    g c y ≤ -293/4000000 := by
  obtain ⟨l,hl,r,hr,hb,hs⟩ := bracket hc hy.1 hy.2
  have ha := (chain_bounds hc hl).1
  have hd := (chain_bounds hc hr).2
  have hv := h.2 _ _ ha (hb.1.trans hb.2) hd
  have hu (w) (hw : w ∈ Icc (angle l) (angle r)) :=
    h.1 w ⟨ha.trans hw.1, hw.2.trans hd⟩
  have l0 := hg l hl
  have r0 := hg r hr
  rcases le_total c (3/100) with hm|hm
  · exact cell (fun w hw => (hu w hw).1) hv.1 hv.2.1 hs (by norm_num)
      l0.1 r0.1 l0.2.1 r0.2.1 ⟨hx.1,hm⟩ hb
  · exact cell (fun w hw => (hu w hw).2) hv.2.1 hv.2.2 hs (by norm_num)
      l0.2.1 r0.2.1 l0.2.2 r0.2.2 ⟨hm,hx.2⟩ hb

/-- The two preparations may differ at the same tilt because their
paired offers agree. The hypotheses include both checks at that tilt. -/
theorem all_angles (g h : ℝ → ℝ → ℝ)
    (gl : regular g 0 990000) (gh : regular h 990000 1000000)
    (lg : gridCheck g (0::lowerGrid)) (hg : gridCheck h (990000::upperGrid))
    {c t : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (ht : t ∈ Icc (0:ℝ) 1) :
    (if t < 99/100 then g else h) c (arcsin t) ≤ -293/4000000 := by
  split
  · rename_i hlt
    apply on_grid lower_spacing gl lg hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.1]
  · rename_i hge
    apply on_grid upper_spacing gh hg hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.2]

end
end N18.Interpolation.Chord

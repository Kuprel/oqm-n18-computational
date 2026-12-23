import N18.Radial.WindowLinks

namespace N18.Interpolation.LabelLaw.Ball
open Real Set
noncomputable section

namespace Mesh

structure Panel where
  lo : ℕ
  hi : ℕ
  da : ℕ
  dc : ℕ
  heights : List ℕ
  biases : List ℕ

def Panel.valid (g : Panel) : Bool :=
  check close (g.lo*1000000) (g.hi*1000000) g.da g.heights &&
  check step 60000 70000 g.dc g.biases

def Covers (g : Panel) (t c : ℝ) : Prop :=
  ∃ a ∈ g.heights, ∃ b ∈ g.biases,
    |arcsin t-arc a| ≤ rad g.da ∧ |c-rad b| ≤ rad g.dc

theorem arc_units (n : ℕ) : arc (n * 1000000) = arcsin (rad n) := by
  unfold arc rad
  push_cast
  congr 1
  ring

theorem Panel.spec {g : Panel} (h : g.valid = true) {c t : ℝ}
    (hc : c ∈ Icc (3/50:ℝ) (7/100)) (ht : t ∈ Icc (rad g.lo) (rad g.hi)) :
    Covers g t c := by
  rw [valid,Bool.and_eq_true] at h
  have hs : Sound close arc := @close_spec
  have ha : arcsin t ∈ Icc (arc (g.lo*1000000)) (arc (g.hi*1000000)) := by
    rw [arc_units,arc_units]
    exact ⟨arcsin_le_arcsin ht.1,arcsin_le_arcsin ht.2⟩
  have hb : c ∈ Icc (rad 60000) (rad 70000) := by norm_num [rad] at hc ⊢; exact hc
  obtain ⟨a,ma,ea⟩ := check_spec (test := close) (f := arc) @hs h.1 ha
  obtain ⟨b,mb,eb⟩ := check_spec (test := step) (f := rad) @step_spec h.2 hb
  exact ⟨a,ma,b,mb,ea,eb⟩

def chain (b a : ℕ) : List Panel → Bool
  | [] => decide (a = b)
  | g::gs => decide (g.lo = a) && g.valid && chain b g.hi gs

theorem series {a b : ℕ} {gs : List Panel} (h : chain b a gs = true)
    {c t : ℝ} (hc : c ∈ Icc (3/50:ℝ) (7/100)) (ht : rad a < t ∧ t ≤ rad b) :
    ∃ g ∈ gs, Covers g t c := by
  induction gs generalizing a with
  | nil =>
    have he : a = b := of_decide_eq_true h
    rw [he] at ht
    exact (not_lt_of_ge ht.2 ht.1).elim
  | cons g gs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt t (rad g.hi) with hi|hi
    · exact ⟨g,List.mem_cons_self,Panel.spec h.1.2 hc ⟨by rw [h.1.1]; exact ht.1.le,hi⟩⟩
    · obtain ⟨k,hk,e⟩ := ih h.2 ⟨hi,ht.2⟩
      exact ⟨k,List.mem_cons_of_mem _ hk,e⟩

theorem panels {a b : ℕ} {g : Panel} {gs : List Panel} (h : chain b a (g::gs) = true)
    {c t : ℝ} (hc : c ∈ Icc (3/50:ℝ) (7/100)) (ht : t ∈ Icc (rad a) (rad b))
    (hm : g.lo ≤ g.hi) : ∃ k ∈ g::gs, Covers k t c := by
  rcases ht.1.eq_or_lt with e|e
  · simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨g,List.mem_cons_self,Panel.spec h.1.2 hc ?_⟩
    rw [← e,← h.1.1]
    exact ⟨le_rfl,div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num)⟩
  · exact series h hc ⟨e,ht.2⟩

end Mesh
end
end N18.Interpolation.LabelLaw.Ball

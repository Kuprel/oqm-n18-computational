import N18.Radial.ChartLatitudeLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Area
open Mesh Real


def Done (t₀ t₁ c₀ c₁ : ℕ) : Prop :=
  ∀ {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1),
    t ∈ Ico (rad t₀) (rad t₁) → bias p ∈ Icc (rad c₀) (rad c₁) →
      Shape E → Bridge.paid hp h.2 ht E

theorem lift {B : Chart.Series.Block} {s w d f : ℕ} (pass : Cover.valid B s w d f = true) :
    Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  intro p t E hp h ht r k he
  exact Cover.paid hp h ht pass ⟨⟨r.1,r.2.le⟩,k,Or.inl r.2⟩ he

variable {a b c i j k : ℕ}

theorem across (h₁ : Done a b i j) (h₂ : Done a b j k) : Done a b i k := by
  intro p t E hp h ht r u he
  rcases le_total (bias p) (rad j) with e|e
  · exact h₁ hp h ht r ⟨u.1,e⟩ he
  · exact h₂ hp h ht r ⟨e,u.2⟩ he

theorem above (h₁ : Done a b i j) (h₂ : Done b c i j) : Done a c i j := by
  intro p t E hp h ht r u he
  rcases lt_or_ge t (rad b) with e|e
  · exact h₁ hp h ht ⟨r.1,e⟩ u he
  · exact h₂ hp h ht ⟨e,r.2⟩ u he

theorem fullBias {p : ℝ} (h : p ∈ Icc (53/100:ℝ) (107/200)) :
    bias p ∈ Icc (rad 60000) (rad 70000) := by
  constructor <;> norm_num [bias,rad] <;> linarith only [h.1,h.2]

theorem close (low : Done 0 b 60000 70000)
    (high : ∀ {p t : ℝ} (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200))
      (ht : t ∈ Icc (0:ℝ) 1), rad b ≤ t → ∀ E, Shape E → Bridge.paid hp h.2 ht E) :
    Bridge.smallChecks := by
  intro p t h ht g _ a _ c _ _ _ hp _ _ E he
  rcases lt_or_ge t (rad b) with e|e
  · exact low hp h ht ⟨by simpa [rad] using ht.1,e⟩ (fullBias h) he
  · exact high hp h ht e E he

def rows (g : Mesh.Panel) (x y : ℕ) :=
  g.heights.filter fun n => decide (n ≤ 1000000000000 ∧
    (x = 0 ∨ (x + g.da) * 1000000 ≤ n) ∧ n + g.da * 1000000 < y * 1000000)

def cols (g : Mesh.Panel) (x y : ℕ) :=
  g.biases.filter fun n => decide ((x = 60000 ∨ x + g.dc ≤ n) ∧
    (y = 70000 ∨ n + g.dc ≤ y))

variable {g : Mesh.Panel} {u v : ℕ}

theorem height (ha : u ∈ rows g a b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : |arcsin t - arc u| ≤ rad g.da) : t ∈ Ico (rad a) (rad b) := by
  obtain ⟨e,l,z⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
  have t1 : (u:ℝ) ≤ 1000000000000 := by exact_mod_cast e
  have t2 : (u:ℝ) + g.da * 1000000 < b * 1000000 := by exact_mod_cast z
  have r := (abs_sin_sub_sin_le _ _).trans h
  rw [arc, sin_arcsin (by linarith [ht.1]) ht.2,
    sin_arcsin (by linarith [Nat.cast_nonneg (α:=ℝ) u]) (by linarith only [t1]),abs_le] at r
  constructor
  · rcases l with rfl|l
    · simpa [rad] using ht.1
    have e1 : ((a:ℝ) + g.da) * 1000000 ≤ u := by exact_mod_cast l
    unfold rad at r ⊢
    linarith only [e1,r.1]
  · unfold rad at r ⊢
    linarith only [t2,r.2]

theorem column (hb : v ∈ cols g i j) {p : ℝ} (h : p ∈ Icc (53/100:ℝ) (107/200))
    (r : |bias p-rad v| ≤ rad g.dc) : bias p ∈ Icc (rad i) (rad j) := by
  obtain ⟨l,z⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
  rw [abs_le] at r
  unfold rad at r
  constructor
  · rcases l with rfl|l
    · exact (fullBias h).1
    have e : (i:ℝ) + g.dc ≤ v := by exact_mod_cast l
    unfold rad
    linarith only [e,r.1]
  · rcases z with rfl|z
    · exact (fullBias h).2
    have e : (v:ℝ) + g.dc ≤ j := by exact_mod_cast z
    unfold rad
    linarith only [e,r.2]

theorem whole (done : Done a b i j) (ha : u ∈ rows g a b) (hb : v ∈ cols g i j)
    {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad g.da) (s : |bias p-rad v| ≤ rad g.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  done hp h ht (height ha ht r) (column hb h s) he

theorem count {n : ℕ}
    (h : (rows g a b).Nodup ∧ (cols g i j).Nodup ∧
      (rows g a b).length * (cols g i j).length = n) :
    ((rows g a b).product (cols g i j)).Nodup ∧
      ((rows g a b).product (cols g i j)).length = n :=
  ⟨h.1.product h.2.1,(List.length_product (l₁:=rows g a b) (l₂:=cols g i j)).trans h.2.2⟩

end Chart.Latitude.Area
end
end N18.Interpolation.LabelLaw.Ball

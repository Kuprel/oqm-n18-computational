import N18.Radial.MeshSupports

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase Hats

theorem blend_mono {t x y u v : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₀ : x ≤ u) (h₁ : y ≤ v) :
    blend t x y ≤ blend t u v :=
  add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₁ ht.1)

namespace Tile

def value (p : Tile) (V : Bool → Bool → ℝ) (R : Frame) :=
  bilinear (p.α R) (p.β R) (V false false) (V false true) (V true false) (V true true)

theorem monotone {p : Tile} {V D : Bool → Bool → ℝ} {R : Frame} (hR : p.owns R)
    (h : ∀ j k, D j k ≤ V j k) : p.value D R ≤ p.value V R := by
  obtain ⟨ht,hs⟩ := p.inside hR
  exact blend_mono ht (blend_mono hs (h _ _) (h _ _)) (blend_mono hs (h _ _) (h _ _))

theorem above {p : Tile} {V : Bool → Bool → ℝ} {R : Frame} (hR : p.owns R)
    {a : ℝ} (h : ∀ j k, a ≤ V j k) : a ≤ p.value V R := by
  have v := monotone (D := fun _ _ => a) hR h
  simpa only [value,bilinear,blend_repeat] using v

def capAt (p : Tile) (i : Slot) (u v : ℝ) (j k : Bool) :=
  chooseSide u v j * majorFactor i (p.e-p.d) (chooseSide p.d p.e k)

theorem cap_bound {p : Tile} {V : Bool → Bool → ℝ} {R : Frame} (hR : p.owns R)
    {i : Slot} {u v : ℝ} (h : ∀ j k, p.capAt i u v j k ≤ V j k) :
    tensorCap i p.d p.e (p.α R) (p.β R) u v ≤ p.value V R :=
  monotone hR h

def upperRise (p : Tile) (l m x : ℝ) :=
  (sin x-l)/(m-l) + sin p.b*(p.b-p.a)^2/(8*(m-l))

def Controls (p : Tile) (l m r : ℝ) (i : Slot) (V : Bool → Bool → ℝ) : Prop :=
  ((sin p.b ≤ l ∧ l < m ∨ r ≤ sin p.a ∧ m < r) ∧ ∀ j k, 0 ≤ V j k) ∨
  (l < m ∧ l ≤ sin p.a ∧ sin p.b ≤ m ∧
    ∀ j k, p.capAt i (p.upperRise l m p.a) (p.upperRise l m p.b) j k ≤ V j k) ∨
  (m < r ∧ m ≤ sin p.a ∧ sin p.b ≤ r ∧
    ∀ j k, p.capAt i (1-(sin p.a-m)/(r-m)) (1-(sin p.b-m)/(r-m)) j k ≤ V j k) ∨
  (∀ j k, 1 ≤ V j k)

theorem height_bounds {p : Tile} {R : Frame} (hR : p.owns R) :
    sin p.a ≤ sin (latitude R) ∧ sin (latitude R) ≤ sin p.b := by
  rw [latitude_eq]
  exact ⟨hR.1.1.le,hR.1.2⟩

theorem Controls.valid {p : Tile} {V : Bool → Bool → ℝ} {R : Frame} (hR : p.owns R)
    (h : Interior R) {l m r : ℝ} (hs : Knots l m r)
    {i : Slot} (hc : p.Controls l m r i V) :
    hat l m r (sin (latitude R)) * slot R i ≤ p.value V R := by
  obtain ⟨ha,hb⟩ := p.inside hR
  obtain ⟨hu,hv⟩ := height_bounds hR
  rcases hc with ⟨he,hc⟩ | ⟨hm,h₀,h₁,hc⟩ | ⟨hm,h₀,h₁,hc⟩ | hc
  · have ht : (sin (latitude R) ≤ l ∧ l < m) ∨ (r ≤ sin (latitude R) ∧ m < r) := by
      rcases he with ⟨u,v⟩|⟨u,v⟩
      · exact .inl ⟨hv.trans u,v⟩
      · exact .inr ⟨u.trans hu,v⟩
    rw [hat_zero hs ht,zero_mul]
    exact above hR hc
  · rw [hat_up hs hm ⟨h₀.trans hu,hv.trans h₁⟩,h.regular]
    have g := right_product p.lat p.horiz.le ha hb hm i h₀
    rw [p.lat_blend,p.lon_blend] at g
    exact g.trans (cap_bound hR hc)
  · rw [hat_down hs hm ⟨h₀.trans hu,hv.trans h₁⟩,h.regular]
    have g := left_product p.lat p.horiz.le ha hb hm i h₁
    rw [p.lat_blend,p.lon_blend] at g
    exact g.trans (cap_bound hR hc)
  · exact ((mul_le_of_le_one_right (hat_range hs _).1 (slot_le R i)).trans
      (hat_range hs _).2).trans (above hR hc)

end Tile
end Mesh
end
end N18.Interpolation.LabelLaw.Ball

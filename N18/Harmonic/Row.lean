import N18.Harmonic.PriceTest

/-!
# Interpolation of the angular sums and the trapezoid bound
-/
noncomputable section
namespace N18.Harmonic

def rowTest (g : Grid) (m j : Bool) (c s t h α : ℝ) (v : Vec) (z y : ℝ) :=
  total g.lon (fun r => supportTest m j c s t h α v z y r.X r.Y)

def Controls (g : Grid) (m j : Bool) (c s t h : ℝ) (P : Lat → Ray → ℝ) :=
  ∀ p ∈ g.lat, ∀ r ∈ g.lon, ∀ y, p.bottom ≤ y → y ≤ p.top →
    demand j (dil m) c s t h p.Z y r.X ≤ P p r

theorem fee_controls {m : Bool} {l a : Law} {g : Grid} {c s t h : ℝ}
    (hg : Checked m g) (hl : Law.check m l = true) (ha : Law.check m a = true)
    (d : Between l a c s) (w : Through (extended g.tilt) t h) (j : Bool) :
    Controls g m j c s t h (d.fee w j) :=
  fun p _ _ hr _ hy hy' => fee_bound hl ha d w p ⟨hy,hy'⟩ (hg.rays _ hr) j

variable {m j : Bool} {c s t h α z y : ℝ} {P : Lat → Ray → ℝ} {g : Grid}

theorem row_node (hg : Checked m g) (hP : Controls g m j c s t h P)
    (ha : 0 ≤ α) (v : Vec) {p : Lat} (hp : p ∈ g.lat)
    (hy : p.bottom ≤ y) (hy' : y ≤ p.top) :
    rowTest g m j c s t h α v p.Z y ≤ total g.lon (score α v P p) := by
  refine total_mono _ fun r hr => ?_
  rw [supportTest,atomAt_grid (hg.atoms _ hp)]
  exact max_le_max (mul_le_mul_of_nonneg_left (hP _ hp _ hr y hy hy') ha) le_rfl

theorem total_avg {β : Type} (u : Mix) (l : List β) (f g : β → ℝ) :
    total l (fun p => u.avg (f p) (g p)) = u.avg (total l f) (total l g) := by
  simp only [Mix.avg,total_add,total_mul_left]

theorem row_segment (hg : Checked m g) (hP : Controls g m j c s t h P)
    (ha : 0 ≤ α) (v : Vec) {p q : Lat} (hp : p ∈ g.lat) (hq : q ∈ g.lat)
    (hn : p.next q = true) (hy : 0 ≤ y) (he : z^2 + y^2 = 1)
    (hl : p.Z ≤ z) (hr : z ≤ q.Z) (u : Mix) (hu : u.avg p.Z q.Z = z) :
    rowTest g m j c s t h α v z y ≤
      u.avg (total g.lon (score α v P p)) (total g.lon (score α v P q)) := by
  obtain ⟨u',a,b,ha₁,ha₂,hb₁,hb₂,he₁,he₂⟩ :=
    Lat.part hn (hg.atoms _ hp) (hg.atoms _ hq) he hy hl hr
  have eu : u' = u := by
    have hd : p.Z < q.Z := (Lat.link hn).1
    have ez : (u'.a-u.a)*(p.Z-q.Z)=0 := by
      unfold Mix.avg at he₁ hu
      linarith only [he₁, hu, congrArg (· * q.Z) u'.unit,congrArg (· * q.Z) u.unit]
    have ea := sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_right (sub_ne_zero.mpr hd.ne))
    have eb : u'.b = u.b := by linarith only [ea,u'.unit,u.unit]
    cases u'
    cases u
    congr
  subst u'
  refine le_trans ?_ (u.mono (row_node hg hP ha v hp ha₁ ha₂) (row_node hg hP ha v hq hb₁ hb₂))
  unfold rowTest
  rw [← total_avg,← hu,← he₂]
  exact total_mono _ fun r _ => test_along m j v c s t h ha (hg.atoms _ hp) hn u a b r.X r.Y

theorem row_exact (hg : Checked m g) (hP : Controls g m j c s t h P)
    (ha : 0 ≤ α) (v : Vec) {p : Lat} (hp : p ∈ g.lat)
    (hy : 0 ≤ y) (he : p.Z^2 + y^2 = 1) :
    rowTest g m j c s t h α v p.Z y ≤ total g.lon (score α v P p) := by
  obtain ⟨_,_,e,f⟩ := Lat.ok (hg.atoms _ hp)
  exact row_node hg hP ha v hp (by nlinarith only [he,e,hy]) (by nlinarith only [he,f,p.high])

theorem expect_scale (g : Grid) (hn : 0 < g.lon.length) (f : Lat → Ray → ℝ) :
    total g.lat (fun p => 2*total g.lon (f p)*p.weight) =
      2*g.lon.length*expect g f := by
  rw [expect,← total_mul_left]
  have h : 0 < (g.lon.length:ℝ) := Nat.cast_pos.mpr hn
  refine total_eq _ fun p _ => ?_
  field_simp

open Radial MeasureTheory in
theorem row_upper (hg : Checked m g) (hP : Controls g m j c s t h P)
    (ha : 0 ≤ α) (v : Vec) (f : E → ℝ) (hf : Integrable f)
    (h : ∀ x : E, ∃ y, 0 ≤ y ∧ |height x|^2+y^2=1 ∧
        f x ≤ lengthMass x * (2*rowTest g m j c s t h α v |height x| y)) :
    ∫ x, f x ≤ 2*Radial.total pole * (2*g.lon.length * expect g (score α v P)) := by
  rw [← expect_scale g hg.size.1]
  refine Trapezoid.mean_bound hg.lat (fun p => 2*Harmonic.total g.lon (score α v P p)) f hf ?_
  intro x
  obtain ⟨y,hy,he,hf⟩ := h x
  refine ⟨_,hf,?_,?_⟩
  · intro p hp e
    rw [e] at he ⊢
    exact mul_le_mul_of_nonneg_left (row_exact hg hP ha v hp hy he) (by norm_num)
  · intro p hp q hq hn hl hr u hu
    rw [u.const_mul]
    exact mul_le_mul_of_nonneg_left (row_segment hg hP ha v hp hq hn hy he hl hr u hu) (by norm_num)

#print axioms row_upper
end N18.Harmonic

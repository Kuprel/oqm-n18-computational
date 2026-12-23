import N18.Radial.ChartFirstInlandSweep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn
open Mesh Tiny.Arch First.Inland First.Inland.Arch


def Done (a b i j : ℕ) : Prop :=
  ∀ {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1),
    First.Inland.Area.Span a b t → bias p ∈ Icc (rad i) (rad j) →
    Shape E → Offers.paid hp hq ht E

variable {a b c i j k : ℕ}

theorem across (h₁ : Done a b i j) (h₂ : Done a b j k) : Done a b i k := by
  intro p t E hp h ht r u he
  rcases le_total (bias p) (rad j) with e|e
  · exact h₁ hp h ht r ⟨u.1,e⟩ he
  · exact h₂ hp h ht r ⟨e,u.2⟩ he

theorem above (h₁ : Done a b i j) (h₂ : Done b c i j) : Done a c i j := by
  intro p t E hp h ht r u he
  rcases lt_or_ge t (rad b) with e|e
  · exact h₁ hp h ht ⟨⟨r.1.1,e.le⟩,Or.inl e⟩ u he
  · exact h₂ hp h ht ⟨⟨e,r.1.2⟩,r.2⟩ u he

theorem lift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : First.Inland.Arch.verified i j a b polar ss = true) : Done a b i j := by
  intro p t E hp hq ht hi hc he
  obtain ⟨v,test⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨z,g⟩ := of_decide_eq_true v
  have tr : t < rad b := hi.2.resolve_right z.ne
  have tl : rad a ≤ t := hi.1.1
  have hD : depth t ∈ Ioc ((1000000-(b:ℚ):ℚ):ℝ) ((1000000-(a:ℚ):ℚ):ℝ) := by
    push_cast
    unfold rad at tl tr
    unfold depth
    constructor <;> linarith only [tl,tr]
  obtain ⟨l,s,pass,hx⟩ := hit _ test hD
  refine quick_paid hp hq ht pass ?_ ?_ ?_ he
  · simpa only [Belt.slab,window,rad,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using hc
  · simp only [Belt.slab,tiltAt,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    unfold depth at hx
    constructor <;> linarith only [hx.1,hx.2]
  · change polar = true ↔ 99/100 ≤ t
    unfold rad at tl tr
    split at g
    · next e =>
      have k : (990000:ℝ) ≤ a := by exact_mod_cast g
      exact ⟨fun _ => by linarith only [k,tl],fun _ => e⟩
    · next e =>
      have k : (b:ℝ) ≤ 990000 := by exact_mod_cast g
      exact ⟨fun eq => (e eq).elim,fun q => by linarith only [k,tr,q]⟩


end Chart.Latitude.Dawn
end
end N18.Interpolation.LabelLaw.Ball

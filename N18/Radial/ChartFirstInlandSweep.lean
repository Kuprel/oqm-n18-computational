import N18.Radial.ChartFirstInlandArch
import N18.Radial.ChartFirstInlandArea

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Arch
open Mesh Tiny.Arch
open N18.Radial.TinyNative.Delta

variable (C : Belt)

def prototype := desk (C.slab 0 0) (fun _ => [])

def sweep (a b : ℚ) (ss : List RunRow) := C.checks b (prototype C) a ss

theorem hit {a b : ℚ} {ss : List RunRow} (h : sweep C a b ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) b) :
    ∃ t, ∃ s : RunRow, quick (C.slab t s.stop) s.path s.steps s.turns s.warm = true ∧
      x ∈ Icc (t:ℝ) s.stop := by
  induction ss generalizing a with
  | nil =>
    have h' : b ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons s ss ih =>
    change (quick (C.slab a s.stop) s.path s.steps s.turns s.warm && sweep C s.stop b ss) = true at h
    obtain ⟨v,g⟩ := (Bool.and_eq_true ..).mp h
    rcases le_or_gt x (s.stop:ℝ) with e|e
    · exact ⟨a,s,v,hx.1.le,e⟩
    exact ih g ⟨e,hx.2⟩

def window (i j : ℕ) (polar : Bool) : Belt :=
  ⟨i/1000000,j/1000000,polar⟩

def verified (i j a b : ℕ) (polar : Bool) (ss : List RunRow) :=
  decide (b < 1000000 ∧ (if polar then 990000 ≤ a else b ≤ 990000)) &&
    sweep (window i j polar) (1000000-(b:ℚ)) (1000000-(a:ℚ)) ss

theorem lift {i j a b : ℕ} {polar : Bool} {ss : List RunRow}
    (h : verified i j a b polar ss = true) : Area.Done a b i j := by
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
  refine quick_paid hp hq.2 ht pass ?_ ?_ ?_ he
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

end Chart.First.Inland.Arch
end
end N18.Interpolation.LabelLaw.Ball

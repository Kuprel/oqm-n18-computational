import N18.Radial.ChartTinyArchRetain
import N18.Radial.ChartTinyDeltaRoute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


theorem reaches_mem {a u : ℚ} {ss : List Fence} (h : reaches u a ss = true)
    (ha : 0 ≤ a) {s : Fence} (hs : s ∈ ss) : 0 ≤ s.l ∧ s.l < s.u := by
  induction ss generalizing a with
  | nil => contradiction
  | cons v vs ih =>
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨he,hl⟩ := of_decide_eq_true h₁
    rcases List.mem_cons.mp hs with rfl|hs
    · rw [he]; exact ⟨ha,hl⟩
    exact ih h₂ (ha.trans hl.le) hs

theorem reaches_hit {a u : ℚ} {ss : List Fence} (h : reaches u a ss = true)
    {x : ℝ} (hx : x ∈ Ioc (a:ℝ) u) : ∃ s ∈ ss, x ∈ Ioc (s.l:ℝ) s.u := by
  induction ss generalizing a with
  | nil =>
    have h' : u ≤ a := of_decide_eq_true h
    exact (hx.1.not_ge (hx.2.trans (Rat.cast_le.mpr h'))).elim
  | cons v vs ih =>
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp h
    obtain ⟨he,_⟩ := of_decide_eq_true h₁
    rcases le_or_gt x (v.u:ℝ) with hv|hv
    · exact ⟨v,List.mem_cons_self ..,by rw [he]; exact ⟨hx.1,hv⟩⟩
    obtain ⟨s,hs,hy⟩ := ih h₂ ⟨hv,hx.2⟩
    exact ⟨s,List.mem_cons_of_mem _ hs,hy⟩

abbrev Route := Ring → List Fence

def usable (P : Route) := Ring.all.all fun w => reaches w.span 0 (P w)

structure Plot where
  b : Panel
  l : ℚ
  u : ℚ

def plots (P : Route) :=
  Ring.all.flatMap fun w => (P w).flatMap fun s =>
    (List.range (2^s.n)).map fun j => Plot.mk ⟨w,s.n,j⟩ s.l s.u

def corridors (P : Route) : List Corridor :=
  Ring.all.map fun w => ⟨Native.kind w.C,w.b,w.pos,P w⟩

def parcel (p : Plot) : Parcel := ⟨directions p.b,p.l,p.u⟩

theorem corridors_eq (P : Route) :
    (corridors P).flatMap Corridor.parcels = (plots P).map parcel := by
  simp only [corridors,plots,Corridor.parcels,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def]
  rfl

theorem plots_ok {P : Route} (h : usable P = true) {p : Plot} (hp : p ∈ plots P) :
    p.b.good ∧ 0 ≤ p.l ∧ p.l < p.u := by
  obtain ⟨w,hw,hv⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,hj⟩ := List.mem_flatMap.mp hv
  obtain ⟨j,hm,rfl⟩ := List.mem_map.mp hj
  exact ⟨List.mem_range.mp hm,reaches_mem (List.all_eq_true.mp h w hw) le_rfl hs⟩

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

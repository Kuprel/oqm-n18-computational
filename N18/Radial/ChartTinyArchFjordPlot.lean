import N18.Radial.ChartTinyArchFjordAnchor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

def factor (q : ℚ) (b : BandData) : ℚ := if b.north then 1 else q

def ridge (g : Base) (b : BandData) (l u : ℚ) :=
  let v := Fjord.stretch g*u
  Fjord.ridge g b (b.shift l v) (sweepAt g b l v)

def splitY (g : Base) (b : BandData) (l u : ℚ) :=
  if b.north then l else (ridge g b l u).breakpoint l u

def discard (T : Tilt) (g : Base) (q : ℚ) (B : Panel) (l u : ℚ) :=
  piece T B (q*l) (q*splitY g (directions B) l u)

def active (T : Tilt) (g : Base) (q : ℚ) (B : Panel) (l u : ℚ) :=
  let t := factor q (directions B)
  piece T B (t*splitY g (directions B) l u) (t*u)

def omitted (T : Tilt) (g : Base) (q : ℚ) (P : Route) :=
  merge (plots P) fun y => discard T g q y.b y.l y.u

def retainedSet (T : Tilt) (g : Base) (q : ℚ) (P : Route) :=
  merge (plots P) fun y => active T g q y.b y.l y.u

theorem splitY_mem (g : Base) (b : BandData) {l u : ℚ} (h : l ≤ u) :
    splitY g b l u ∈ Icc l u := by
  rw [splitY]
  split
  · exact ⟨le_rfl,h⟩
  rw [Beam.breakpoint]
  split
  · exact ⟨le_min h (le_max_left _ _),min_le_left _ _⟩
  exact ⟨h,le_rfl⟩

theorem omitted_meas (T : Tilt) (g : Base) (q : ℚ) (P : Route) :
    MeasurableSet (omitted T g q P) := merge_meas (fun _ _ => piece_meas ..)

theorem omitted_partner {T : Tilt} {g : Base} {q : ℚ} {P : Route} {x : Table}
    (hx : x ∈ omitted T g q P) : ¬ primary x := by
  obtain ⟨y,_,hy⟩ := hx
  apply y.b.sector.other _ hy.1
  intro hn
  change x ∈ Floe.discard T g q y.b y.l y.u at hy
  rw [Floe.discard,splitY,if_pos ((north_iff y.b).mpr hn)] at hy
  exact (piece_lt hy).not_ge hy.1.2.1.2

theorem plots_cover (T : Tilt) {q : ℚ} (hq : 1 ≤ q) {P : Route} (h : usable P = true) :
    ∀ᵐ x ∂tableLaw, ∃ p ∈ plots P, x ∈ piece T p.b (factor q (directions p.b)*p.l)
      (factor q (directions p.b)*p.u) := by
  filter_upwards [no_roots T] with x hx
  obtain ⟨w,hw,he,hy⟩ := Ring.cover T x
  let a := factor q (directions ⟨w,0,0⟩)
  have h₁ : 1 ≤ (a:ℝ) := by
    have hz : 1 ≤ a := by unfold a factor; split <;> first | exact hq | exact le_rfl
    exact_mod_cast hz
  have ha := zero_lt_one.trans_le h₁
  have hy' := lt_of_le_of_ne hy.1 (hx w hw).symm
  have h' : w.y T x.1.1 / a ∈ Ioc ((0:ℚ):ℝ) w.span := by
    rw [Rat.cast_zero]
    exact ⟨div_pos hy' ha,(div_le_self hy.1 h₁).trans hy.2⟩
  obtain ⟨s,hs,hv⟩ := reaches_hit (List.all_eq_true.mp h w hw) h'
  obtain ⟨j,hj,hθ⟩ := Dyadic.index s.n (rect_range T.rot x.1.1).2
  have hl : ((a*s.l:ℚ):ℝ) < w.y T x.1.1 := by
    rw [Rat.cast_mul,mul_comm]
    exact (lt_div_iff₀ ha).mp hv.1
  have hu : w.y T x.1.1 ≤ ((a*s.u:ℚ):ℝ) := by
    rw [Rat.cast_mul,mul_comm]
    exact (div_le_iff₀ ha).mp hv.2
  refine ⟨⟨⟨w,s.n,j⟩,s.l,s.u⟩,List.mem_flatMap.mpr ⟨w,hw,List.mem_flatMap.mpr
    ⟨s,hs,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩⟩,
    piece_mem ⟨?_,⟨hl.le,hu⟩,hθ⟩ hl⟩
  exact congrArg (fun z : Table => (z.1.2,z.2)) he

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

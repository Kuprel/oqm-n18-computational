import N18.Radial.ChartTinyDyadic

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Fixed Fixed.Interval Real N18.Interpolation.LabelLaw.Ball.Offers


namespace Dyadic

theorem index_pos (n : ℕ) {u : ℝ} (hu : 0 < u) (m : ℕ) (hm : u ≤ grid n m) :
    ∃ i < m, u ∈ Icc (grid n i) (grid n (i+1)) := by
  induction m with
  | zero => simp [grid] at hm; exact (hu.not_ge hm).elim
  | succ m ih =>
    rcases le_total (grid n m) u with h|h
    · exact ⟨m,Nat.lt_succ_self m,h,hm⟩
    obtain ⟨i,hi,g⟩ := ih h
    exact ⟨i,hi.trans (Nat.lt_succ_self _),g⟩

theorem index (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ i < 2^n, u ∈ Icc (grid n i) (grid n (i+1)) := by
  rcases hu.1.eq_or_lt with e|e
  · refine ⟨0,by positivity,?_⟩
    rw [← e]
    exact ⟨by simp [grid],by unfold grid; positivity⟩
  refine index_pos n e _ (hu.2.trans ?_)
  rw [grid,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]

end Dyadic

/-- A panel is specified by its root and a dyadic angular interval.
Its endpoints are closed because all bounds are by majorization. -/
structure Panel where
  ring : Ring
  n : ℕ
  j : ℕ
  deriving DecidableEq

namespace Panel
variable (B : Panel)

def good := B.j < 2^B.n

def sector : Sector :=
  ⟨B.ring,Dyadic.grid B.n B.j,Dyadic.grid B.n (B.j+1),Dyadic.grid_mono _ (Nat.le_succ _)⟩

def strip (T : Tilt) := B.sector.strip T

def all (n : ℕ) : List Panel :=
  Ring.all.flatMap fun g => (List.range (2^n)).map (fun i => ⟨g,n,i⟩)

theorem all_good (n : ℕ) (h : B ∈ all n) : B.good := by
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp g
  exact List.mem_range.mp hi

def window (C T Y : Interval) : Window :=
  ⟨C,T,((Series.coefficient B.ring.C.root).add (Y.flip B.ring.pos)).clamp,
    Dyadic.band B.n B.j (B.j+1)⟩

theorem holds (good : B.good) {C U Y : Interval} {T : Tilt} {R : Frame}
    (hc : C.Holds T.c) (hu : U.Holds T.t)
    (hy : Y.Holds ((B.strip T).y R))
    (hθ : (B.strip T).angle R ∈ Icc B.sector.α B.sector.β) :
    (B.window C U Y).Holds T R := by
  refine ⟨hc,hu,?_,Dyadic.band_ok (Nat.le_succ B.j) good hθ⟩
  have e := (B.strip T).projected R
  change T.xi R = (B.ring.C.root:ℝ) + sign B.ring.pos*(B.strip T).y R at e
  have h := (Series.coefficient_ok B.ring.C.root).add (hy.flip B.ring.pos)
  rw [← e] at h
  exact h.clamp ⟨(T.xi_range R).1,(T.xi_range R).2.trans T.k_le⟩

def near (T : Tilt) (w : Ring → ℝ) := {x : Table |
  ∃ g ∈ Ring.all, x = tag g.C.straight g.b x.1.1 ∧ g.y T x.1.1 ∈ Icc 0 (w g)}

theorem full (T : Tilt) (x : Table) : x ∈ near T (fun g => (g.span:ℝ)) :=
  Ring.cover T x

theorem cover (n : ℕ) {T : Tilt} {w : Ring → ℝ} {x : Table} (hx : x ∈ near T w) :
    ∃ B ∈ all n, x ∈ B.sector.area T 0 (w B.ring) := by
  obtain ⟨g,hg,e,hy⟩ := hx
  obtain ⟨j,hj,hθ⟩ := Dyadic.index n (rect_range T.rot x.1.1).2
  refine ⟨⟨g,n,j⟩,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr
    ⟨j,List.mem_range.mpr hj,rfl⟩⟩,?_,hy,hθ⟩
  exact congrArg (fun y : Table => (y.1.2,y.2)) e

end Panel

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

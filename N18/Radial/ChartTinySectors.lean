import N18.Radial.ChartTinyPermit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Real Mesh N18.Interpolation.LabelLaw.Ball.Offers


/-- The twelve radial pieces have disjoint interiors. Each is measured
from its own response root, with the orientation chosen to give a
nonnegative radial variable. -/
structure Ring where
  C : Circle
  b : Bool
  pos : Bool
  deriving DecidableEq

namespace Ring

def parts (b : Bool) : List Ring :=
  [⟨.axis,b,true⟩,⟨.zero,b,true⟩,⟨.half,b,false⟩,⟨.half,b,true⟩,
    ⟨.outer,b,false⟩,⟨.outer,b,true⟩]

def all := parts true ++ parts false

def span (B : Ring) : ℚ :=
  match B.C, B.pos with
  | .axis,_ => 1
  | .zero,_ => 1/4
  | .half,false => 1/4
  | .half,true => 17/80
  | .outer,false => 17/80
  | .outer,true => 3/40

def y (B : Ring) (T : Tilt) (R : Frame) := sign B.pos*(T.xi R - B.C.root)

theorem radius (B : Ring) (T : Tilt) (R : Frame) (h : 0 ≤ B.y T R) :
    T.radius B.C R = B.y T R := by
  have e : |sign B.pos| = 1 := by cases B.pos <;> norm_num [sign]
  exact (show |B.y T R| = T.radius B.C R by rw [y,abs_mul,e,one_mul]; rfl).symm.trans
    (abs_of_nonneg h)

theorem on_label (T : Tilt) (R : Frame) (s b : Bool) :
    ∃ B ∈ parts b, B.C.straight = s ∧ B.b = b ∧ B.y T R ∈ Icc 0 (B.span:ℝ) := by
  have x := (T.xi_range R).1
  have y' := (T.xi_range R).2.trans T.k_le
  cases s
  · rcases le_or_gt (T.xi R) (1/4) with h|h
    · exact ⟨⟨.zero,b,true⟩,by simp [parts],rfl,rfl,by simpa [y,span,Circle.root,sign]
        using (show T.xi R ∈ Icc 0 (1/4:ℝ) from ⟨x,h⟩)⟩
    rcases le_or_gt (T.xi R) (1/2) with k|k
    · refine ⟨⟨.half,b,false⟩,by simp [parts],rfl,rfl,?_⟩
      norm_num [y,span,Circle.root,sign,mem_Icc]; constructor <;> linarith only [h,k]
    rcases le_or_gt (T.xi R) (57/80) with u|u
    · refine ⟨⟨.half,b,true⟩,by simp [parts],rfl,rfl,?_⟩
      norm_num [y,span,Circle.root,sign,mem_Icc]; constructor <;> linarith only [u,k]
    rcases le_or_gt (T.xi R) (37/40) with v|v
    · refine ⟨⟨.outer,b,false⟩,by simp [parts],rfl,rfl,?_⟩
      norm_num [y,span,Circle.root,sign,mem_Icc]; constructor <;> linarith only [u,v]
    refine ⟨⟨.outer,b,true⟩,by simp [parts],rfl,rfl,?_⟩
    norm_num [y,span,Circle.root,sign,mem_Icc]; constructor <;> linarith only [v,y']
  exact ⟨⟨.axis,b,true⟩,by simp [parts],rfl,rfl,by simpa [y,span,Circle.root,sign]
    using (show T.xi R ∈ Icc (0:ℝ) 1 from ⟨x,y'⟩)⟩

theorem cover (T : Tilt) (x : Table) :
    ∃ B ∈ all, x = tag B.C.straight B.b x.1.1 ∧ B.y T x.1.1 ∈ Icc 0 (B.span:ℝ) := by
  obtain ⟨B,h,m,n,a⟩ := on_label T x.1.1 x.1.2 x.2
  refine ⟨B,?_,by rw [m,n]; rfl,a⟩
  rw [all,List.mem_append]
  cases e : x.2
  · exact Or.inr (e ▸ h)
  exact Or.inl (e ▸ h)

end Ring

structure Sector extends Ring where
  α : ℝ
  β : ℝ
  ord : α ≤ β

namespace Sector
variable (B : Sector) (T : Tilt)

def strip : Strip :=
  ⟨T.rot,T.k,B.C.root,sign B.pos,B.α,B.β,T.k_pos,
    by cases B.pos <;> simp [sign],B.ord⟩

def area (l u : ℝ) := {x : Table |
  (x.1.2,x.2) = (B.C.straight,B.b) ∧ x.1.1 ∈ (B.strip T).band l u}

theorem area_meas (l u : ℝ) : MeasurableSet (B.area T l u) := by
  have h : Measurable (fun x : Table => (x.1.2,x.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  exact (h (measurableSet_singleton _)).inter
    ((measurable_fst.comp measurable_fst) ((B.strip T).band_meas l u))

theorem tag_eq {x : Table} {l u : ℝ} (hx : x ∈ B.area T l u) :
    x = tag B.C.straight B.b x.1.1 := by
  obtain ⟨e,h⟩ := Prod.mk.inj hx.1
  rw [← e,← h]
  rfl

theorem other {x : Table} {l u : ℝ} (hx : x ∈ B.area T l u)
    (h : (B.C.straight,B.b) ≠ (true,true)) : ¬primary x :=
  fun e => h (hx.1.symm.trans e)

theorem radius {Y : Frame} (hy : 0 ≤ (B.strip T).y Y) :
    T.radius B.C Y = (B.strip T).y Y :=
  B.toRing.radius T Y hy

end Sector

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

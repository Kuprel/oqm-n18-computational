import N18.Radial.ChartFirstFixedTilt
import N18.Radial.ChartFirstLimbGroup

namespace N18.Radial.Fast.Refine.FixedTilt


theorem eq_zero {x : Word} (h : x.isZero = true) : x = Word.zero := by
  rcases x with ⟨a,b,r⟩
  simp only [Word.isZero,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at h
  rw [h.1.2,h.2,h.1.1]
  rfl

theorem times_zero (x : Word) : x.prod Word.zero = Word.zero := by
  simp only [Word.prod,show Word.zero.isZero = true from rfl,Bool.or_true,if_true]

theorem quiet_of {G : Geometry} (h : stationary G = true) (i : Pair) :
    G.dc i = Word.zero ∧ G.dw i = Word.zero ∧ G.ddw i i = Word.zero := by
  have v : quiet G i = true := by
    simp only [stationary,Bool.and_eq_true] at h
    rcases i with ⟨_|_,_|_⟩
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  simp only [quiet,Bool.and_eq_true] at v
  exact ⟨eq_zero v.1.1,eq_zero v.1.2,eq_zero v.2⟩

def project (p : Partials) :=
  Partials.mk p.v p.x p.xx Word.zero Word.zero Word.zero Word.zero

def trim (B : Triple Partials) :=
  Triple.mk (project B.base) (project B.lat) (project B.axis)

theorem sample_eq (A : Triple Library) (S : Triple Edges.Shelf) (l : Lookup)
    (p : Edges.Request) : sample A S l p = trim (Edges.sample A S l p) := rfl

variable {G : Geometry}

theorem fixed_eq (h : stationary G = true) (B : Triple Partials) (i : Pair) :
    (fixed G (trim B)).h i i = G.hess B (B.bounds G.z G.u) i i := by
  obtain ⟨u,v,t⟩ := quiet_of h i
  simp only [fixed,save4_ok,Limb.diagonalAt,Limb.swing,Geometry.hess,Geometry.extra,
    Geometry.slope,Geometry.rate,u,v,t,times_zero]
  rfl

theorem bound_diag (G : Geometry) (A : Triple Library) (S : Triple Edges.Shelf) (l : Lookup)
    (p : Edges.Request) (i : Pair) :
    (bound G A S l p).h i i = (Edges.bound G A S l p).h i i := by
  unfold bound
  split
  · rename_i h
    rw [sample_eq,fixed_eq h]
    rfl
  · rw [Limb.bound_eq]

end N18.Radial.Fast.Refine.FixedTilt

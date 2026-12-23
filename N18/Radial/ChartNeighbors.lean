import N18.Radial.ChartPartition

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

variable (L : Layout)

variable {n : ℕ}

def accepted (k : Fin (n+1)) (b : Bool) : Bool :=
  if b then decide (0 < k.val) else decide (k.val < n)

theorem place_accepted (k : Fin n) (b : Bool) : accepted (place k b) b = true := by
  cases b <;> simp [accepted,place]

theorem place_eq {a b : Fin n} {d : Bool} (h : place a d = place b d) : a = b := by
  cases d <;> simpa [place] using h

theorem place_get {k : Fin (n+1)} {b : Bool} (h : accepted k b = true) :
    ∃ j : Fin n, place j b = k := by
  cases b
  · simp only [accepted,Bool.false_eq_true,if_false,decide_eq_true_eq] at h
    exact ⟨⟨k.val,h⟩,rfl⟩
  · simp only [accepted,if_true,decide_eq_true_eq] at h
    exact ⟨⟨k.val-1,by omega⟩,Fin.ext (Nat.sub_add_cancel h)⟩

def active (k : L.Sites) (f : Bool × Bool) :=
  accepted k.2.1.2 f.1 && accepted k.2.2 f.2

theorem image (k : L.Sites) (f : Bool × Bool) :
    L.active k f = true ↔ ∃ v : L.Cells, L.location v f.1 f.2 = k := by
  rcases k with ⟨ab,⟨i,j⟩,s⟩
  simp only [active,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨l,hl⟩ := place_get a
    obtain ⟨r,hr⟩ := place_get b
    exact ⟨(ab,⟨i,l⟩,r),by simp [location,hl,hr]⟩
  · rintro ⟨v,hv⟩
    have z : L.active (L.location v f.1 f.2) f = true := by
      simp [active,location,place_accepted]
    rw [hv] at z
    exact (Bool.and_eq_true _ _).mp z

theorem unique {v w : L.Cells} {b d : Bool}
    (h : L.location v b d = L.location w b d) : v = w := by
  rcases v with ⟨ab,⟨i,j⟩,s⟩
  rcases w with ⟨cd,⟨p,q⟩,t⟩
  simp only [location,Prod.mk.injEq,Sigma.mk.injEq] at h
  obtain ⟨rfl,⟨rfl,k⟩,l⟩ := h
  rw [place_eq (eq_of_heq k),place_eq l]

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball

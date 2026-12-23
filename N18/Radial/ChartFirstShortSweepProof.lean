import N18.Radial.ChartFirstShortSweep
import N18.Radial.ChartFirstShortProbeProof

namespace N18.Radial.Fast.ShortProduct.Static

open Refine N18.Interpolation.LabelLaw.Ball.Chart.Fixed

theorem add_repr (x y : Word) : Word.encode (x.add y).interval = x.add y := by
  rw [Word.add]
  split
  · exact repr_light _ rfl
  · rw [Word.pack_ok]
    rfl

theorem right_zero (x : Word) (h : Word.encode x.interval = x) : x.add Word.zero = x := by
  calc
    _ = Word.encode (x.add Word.zero).interval := (add_repr _ _).symm
    _ = Word.encode x.interval := by
      rw [Word.add_ok,Word.zero_ok]
      simp only [Interval.add,Interval.block,zero_mul,add_zero]
    _ = _ := h

theorem add_zero (x y : Word) : (x.add y).add Word.zero = x.add y :=
  right_zero _ (add_repr _ _)

theorem prod_zero (x y : Word) : (x.prod y).add Word.zero = x.prod y :=
  right_zero _ (repr_prod _ _)

theorem zero_add_prod (x y : Word) : Word.zero.add (x.prod y) = x.prod y := by
  calc
    _ = Word.encode (Word.zero.add (x.prod y)).interval := (add_repr _ _).symm
    _ = Word.encode (x.prod y).interval := by
      rw [Word.add_ok,Word.zero_ok]
      simp only [Interval.add,Interval.block,zero_mul,zero_add]
    _ = _ := repr_prod _ _

theorem axes_eq (F : Frame) (y p x : Word) : axes F y p x = Locked.axes F y p x := by
  simp only [axes,Locked.axes,normal_eq,mul_eq,Locked.adjust,Word.sub,
    show Word.zero.opp = Word.zero from rfl,zero_add_prod,add_zero,prod_zero]

theorem bend_eq (d : Locked.Axis) (x xx v w : Word) :
    bend d x xx v w = Locked.bend d x xx v w := by
  simp only [bend,Locked.bend,mul_eq,zero_add_prod,add_zero,prod_zero]

theorem estimate_eq (F : Frame) (D : Two Locked.Axis) (l : Lookup) (q : Edges.Request) :
    estimate F D l q = Locked.estimate F D l q := by
  funext t s
  simp only [estimate,Locked.estimate,derivative,Locked.derivative,bend_eq,measure_eq,mul_eq]

theorem column_eq (F : Frame) (f : Bool) (A : Anchor) (r y p : Word) :
    column F f A r y p = Locked.column F f A r y p := by
  simp only [column,Locked.column,project_eq,nearbyX,normal_eq,mul_eq,axes_eq,estimate_eq,value_eq]

theorem vertex_eq (U : RowFrame) (J : Edges.Store) (K : Two Bool) (y ny : Word) :
    vertex U J K y ny = Locked.vertex U J K y ny := by
  simp only [vertex,Locked.vertex,column_eq]

variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem field_eq (D : Board r k) (I : Input) (b t : Word) (J : Edges.Store) :
    field D I b t J = Locked.field D I b t J := by
  simp only [field,Locked.field,normal_eq,vertex_eq]

theorem atPoint_eq (dual : Bool) (D : Board (fun i => r i+1) (k+1))
    (U : Reserve) (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : ℕ)
    (gamma : Word) (f : ℤ → Bool) :
    atPoint dual D U dy I J M W c t P extra depth q gamma f =
      Locked.atPoint dual D U dy I J M W c t P extra depth q gamma f := by
  rw [atPoint,Locked.atPoint,field_eq]

end N18.Radial.Fast.ShortProduct.Static

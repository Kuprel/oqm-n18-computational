import N18.Radial.ChartFirstIncident

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Pool
open Fast.Refine.Pooled


variable {r : Fin 13 → ℕ} {c : ℕ}

theorem atCorner_rel {α β : Type} (R : α → β → Prop) {a : α} {b : β}
    {f : Cell r c → α} {g : Cell r c → β} (h : R a b) (e : ∀ x, R (f x) (g x))
    (p : Vertex r c) (u v : Bool) :
    R (atCorner a f p u v) (atCorner b g p u v) := by
  have side {k : ℕ} (F : Fin k → α) (G : Fin k → β)
      (s : ∀ j, R (F j) (G j)) (j : Fin (k+1)) (d : Bool) :
      R (atSide a F j d) (atSide b G j d) := by
    unfold atSide
    split_ifs <;> first | exact h | apply s
  exact side _ _ (fun i => side _ _ (fun j => e (p.1,⟨p.2.1.1,i⟩,j)) p.2.2 v) p.2.1.2 u

variable (L : Layout) (D : Pattern L.rows L.cols) (E : Set Table)

def localVolume (x : L.Cells) (u v : Bool) :=
  if divided D x then 0 else volume (L.grid.tile x) x.1 E u v

def portions (p : L.Sites) :=
  ∑ u : Bool, ∑ v : Bool, atCorner 0 (fun x => localVolume L D E x u v) p u v

theorem portions_sum (f : L.Sites → ℝ) :
    (∑ p : L.Sites, portions L D E p * f p) =
      ∑ x : L.Cells, ∑ u : Bool, ∑ v : Bool, localVolume L D E x u v * f (L.location x u v) := by
  simp only [portions,sum_mul]
  rw [sum_comm,sum_comm (f:=fun (x : L.Cells) u => ∑ v : Bool,
    localVolume L D E x u v * f (L.location x u v))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm,sum_comm (f:=fun (x : L.Cells) v =>
    localVolume L D E x u v * f (L.location x u v))]
  exact sum_congr rfl fun v _ => atCorner_sum L _ f u v

def bounded (m : ℤ) (x : ℝ) := 0 ≤ m ∧ x ∈ Icc 0 (mass m)

theorem bounded_add {m n : ℤ} {x y : ℝ} (h : bounded m x) (g : bounded n y) :
    bounded (m+n) (x+y) :=
  ⟨add_nonneg h.1 g.1,add_nonneg h.2.1 g.2.1,by rw [mass_add]; exact add_le_add h.2.2 g.2.2⟩

theorem bounded_zero : bounded 0 0 := ⟨le_rfl,le_rfl,mass_zero.ge⟩

theorem portions_bound (h : ∀ x : L.Cells, ∀ u v : Bool,
    bounded (part D x u) (localVolume L D E x u v)) (p : L.Sites) :
    bounded (Pooled.total D p) (portions L D E p) := by
  have e (u v : Bool) := atCorner_rel bounded bounded_zero (fun x => h x u v) p u v
  have a := bounded_add (bounded_add (e false false) (e false true))
    (bounded_add (e true false) (e true true))
  simp only [portions,Fintype.sum_bool]
  rw [add_comm,add_comm (atCorner _ _ _ false true),add_comm (atCorner _ _ _ true true)]
  exact a

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

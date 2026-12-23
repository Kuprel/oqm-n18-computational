import N18.Radial.ChartTinyArchMoorSalt

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed Quick
set_option maxHeartbeats 550000

def fineLoss (F : Outline.Family) (a : Base) (t : Sky.Tile) :=
  if t.y.l < t.f then
    [Sky.sheet F a t.y.b t.y.l t.f (sweepAt a t.y.b t.y.l (Fjord.stretch a*t.f))]
  else []

def finePanels (D : TinyNative.Key → TinyNative.Node) (g a : Base) (ts : List Parcel) :=
  (Fjord.board g ts).flatMap (fineLoss (Outline.family D) a)

def fineAll (g a : Base) (P : Route) :=
  finePanels Native.table g a ((corridors P).flatMap Corridor.parcels)

def finer (g a : Base) (B : Panel) (l u : ℚ) :=
  let f := splitY g (directions B) l u
  if l < f then [glazed a B l f] else []

theorem refine_eq (g a : Base) (y : Plot) :
    fineLoss (Outline.family Native.table) a
      (Fjord.tile (Fjord.stretch g) g (parcel y)) = finer g a y.b y.l y.u := by
  have hp := fun f => choose_loss a y.b y.l f f
  simp only [↓reduceIte] at hp
  have hj : project g (directions y.b).a.lon ((directions y.b).shift y.l (Fjord.stretch g*y.u)) =
      sweepAt g (directions y.b) y.l (Fjord.stretch g*y.u) := rfl
  by_cases h : (directions y.b).north
  · simp only [Fjord.tile,parcel,h,↓reduceIte,Sky.tile,fineLoss,finer,splitY,lt_self_iff_false]
  simp only [Fjord.tile,parcel,h,Bool.false_eq_true,↓reduceIte,fineLoss,finer,splitY,ridge,hj,hp]

theorem refineSingle {g a : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup a T) {v : ℚ} (d : Dilation a T v) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) (l u : ℚ) (h₀ : 0 ≤ l) (i : Axis) :
    Major (regular (Floe.discard T g v B l u)) (billAt K i)
      ((v:ℝ)*(Arch.Directed.cost U i (finer g a B l u) : ℝ)) := by
  let f := splitY g (directions B) l u
  change Major (regular (piece T B (v*l) (v*f))) _
    ((v:ℝ)*(Arch.Directed.cost U i (if l < f then [glazed a B l f] else []) : ℝ))
  split
  · next hl =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    exact (glowPart h d hu hb h₀ hl i).restrict (piece_sub (mul_lt_mul_of_pos_left hl d.pos))
  next hl =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_nil,List.sum_nil,Rat.cast_zero,mul_zero]
    exact Major.none (fun _ hx => (piece_mono (mul_le_mul_of_nonneg_left (le_of_not_gt hl) d.pos.le) hx).elim)

theorem refineMerged {g a : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup a T) {v : ℚ} (d : Dilation a T v) (hu : ∀ i j, K i j ≤ U i j)
    {ys : List Plot} (good : ∀ y ∈ ys, y.b.good ∧ 0 ≤ y.l) (i : Axis) :
    Major (regular (merge ys (fun y => Floe.discard T g v y.b y.l y.u))) (billAt K i)
      ((v:ℝ)*(Arch.Directed.cost U i (finePanels Native.table g a (ys.map parcel)) : ℝ)) := by
  induction ys with
  | nil =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_nil,finePanels,Fjord.board,
      List.flatMap_nil,List.sum_nil,Rat.cast_zero,mul_zero]
    exact Major.none (by simp [regular,merge])
  | cons y ys ih =>
    have e (a b : List Vane.Pane) : Arch.Directed.cost U i (a++b) = Arch.Directed.cost U i a + Arch.Directed.cost U i b := by
      simp [Arch.Directed.cost,TinyNative.Delta.Directed.quote]
    rw [finePanels,Fjord.board,List.map_cons,List.map_cons,List.flatMap_cons,refine_eq,e,Rat.cast_add,mul_add,merge_cons]
    refine (refineSingle h d hu (good y (List.mem_cons_self ..)).1 y.l y.u (good y (List.mem_cons_self ..)).2 i).pair
      (ih (fun z hz => good z (List.mem_cons_of_mem _ hz))) ?_
    rintro x ⟨hx,hR⟩
    exact hx.elim (fun q => Or.inl ⟨q,hR⟩) (fun q => Or.inr ⟨q,hR⟩)

theorem refineLoss {g a : Base} {T : Tilt} {U : Cells} {K : Bank.Rates} {P : Route}
    (h : Setup a T) {v : ℚ} (d : Dilation a T v) (hu : ∀ i j, K i j ≤ U i j) (ok : usable P = true) (i : Axis) :
    Major (regular (Floe.omitted T g v P)) (billAt K i)
      ((v:ℝ)*(Arch.Directed.cost U i (fineAll g a P) : ℝ)) := by
  rw [fineAll,corridors_eq]
  exact refineMerged h d hu (fun _ hy => ⟨(plots_ok ok hy).1,(plots_ok ok hy).2.1⟩) i


end Floe

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartTinyArchGlowPane

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Glow
open TinyNative.Delta.Glint Fixed Fixed.Interval

open Arch.Directed

theorem glowPart {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) {l u : ℚ} (hl : l < u) (i : Axis) :
    Major ((panel T B l u).cut 1) (billAt K i)
      (TinyNative.Delta.Directed.part U i (glazed g B l u) : ℝ) := by
  have hg (j : Fin 3) := Glow.one_bound h hu hb hl i j
  unfold Major at hg
  choose G hi hn hm hv using hg
  refine ⟨fun x => ∑ j, G j x, integrable_finsetSum _ (fun j _ => hi j),
    fun x => Finset.sum_nonneg (fun j _ => hn j x),
    fun x hx => Finset.sum_le_sum (fun j _ => hm j x hx),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j),TinyNative.Delta.Directed.part,
    sum_three,Rat.cast_sum]
  exact Finset.sum_le_sum fun j _ => hv j

theorem glowSingle {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) (l u : ℚ) (i : Axis) :
    Major (regular (discard T g B l u)) (billAt K i)
      (Arch.Directed.cost U i (Glint.loss Native.table g (directions B) l u) : ℝ) := by
  let f := firstY g (directions B) l u
  change Major (regular (piece T B l f)) _
    (Arch.Directed.cost U i (if l < f then [glazed g B l f] else []) : ℝ)
  split
  · next hl =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    exact (glowPart h hu hb hl i).restrict (piece_sub hl)
  next hl =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_nil,List.sum_nil,Rat.cast_zero]
    exact Major.none (fun _ hx => (piece_mono (le_of_not_gt hl) hx).elim)

def lossesAll (g : Base) (P : Route) :=
  Glint.panels Native.table g ((corridors P).flatMap Corridor.parcels)

theorem glowMerged {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j)
    {ys : List Plot} (good : ∀ y ∈ ys, y.b.good) (i : Axis) :
    Major (regular (merge ys (fun y => discard T g y.b y.l y.u))) (billAt K i)
      (Arch.Directed.cost U i (Glint.panels Native.table g (ys.map parcel)) : ℝ) := by
  induction ys with
  | nil =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_nil,Glint.panels,
      List.flatMap_nil,List.sum_nil,Rat.cast_zero]
    exact Major.none (by simp [regular,merge])
  | cons y ys ih =>
    have e (a b : List Vane.Pane) : Arch.Directed.cost U i (a++b) = Arch.Directed.cost U i a + Arch.Directed.cost U i b := by
      simp [Arch.Directed.cost,TinyNative.Delta.Directed.quote]
    rw [List.map_cons,Glint.panels,List.flatMap_cons,e,Rat.cast_add,merge_cons]
    refine (glowSingle h hu (good y (List.mem_cons_self ..)) y.l y.u i).pair
      (ih (fun z hz => good z (List.mem_cons_of_mem _ hz))) ?_
    rintro x ⟨hx,hR⟩
    exact hx.elim (fun q => Or.inl ⟨q,hR⟩) (fun q => Or.inr ⟨q,hR⟩)

theorem glowLoss {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates} {P : Route}
    (h : Setup g T) (hu : ∀ i j, K i j ≤ U i j) (ok : usable P = true) (i : Axis) :
    Major (regular (omitted T g P)) (billAt K i)
      (Arch.Directed.cost U i (lossesAll g P) : ℝ) := by
  rw [lossesAll,corridors_eq]
  exact glowMerged h hu (fun _ hy => (plots_ok ok hy).1) i


end Glow
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

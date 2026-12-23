import N18.Radial.ChartTinyArchFjordLoss

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open Arch.Directed

theorem glowPart {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) {v : ℚ} (d : Dilation g T v) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) {l u : ℚ} (h₀ : 0 ≤ l) (hl : l < u) (i : Axis) :
    Major ((panel T B (v*l) (v*u)).cut 1) (billAt K i)
      ((v:ℝ)*(TinyNative.Delta.Directed.part U i (glazed g B l u) : ℝ)) := by
  have hg (j : Fin 3) := Floe.one_bound h hu hb d h₀ hl i j
  unfold Major at hg
  choose G hi hn hm hv using hg
  refine ⟨fun x => ∑ j, G j x, integrable_finsetSum _ (fun j _ => hi j),
    fun x => Finset.sum_nonneg (fun j _ => hn j x),
    fun x hx => Finset.sum_le_sum (fun j _ => hm j x hx),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j),TinyNative.Delta.Directed.part,
    sum_three,Rat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hv j

theorem glowSingle {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) {v : ℚ} (d : Dilation g T v) (hu : ∀ i j, K i j ≤ U i j)
    {B : Panel} (hb : B.good) (l u : ℚ) (h₀ : 0 ≤ l) (i : Axis) :
    Major (regular (Floe.discard T g v B l u)) (billAt K i)
      ((v:ℝ)*(Arch.Directed.cost U i (loss g B l u) : ℝ)) := by
  let f := splitY g (directions B) l u
  change Major (regular (piece T B (v*l) (v*f))) _
    ((v:ℝ)*(Arch.Directed.cost U i (if l < f then [glazed g B l f] else []) : ℝ))
  split
  · next hl =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    exact (glowPart h d hu hb h₀ hl i).restrict (piece_sub (mul_lt_mul_of_pos_left hl d.pos))
  next hl =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_nil,List.sum_nil,Rat.cast_zero,mul_zero]
    exact Major.none (fun _ hx => (piece_mono (mul_le_mul_of_nonneg_left (le_of_not_gt hl) d.pos.le) hx).elim)

theorem glowMerged {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates}
    (h : Setup g T) {v : ℚ} (d : Dilation g T v) (hu : ∀ i j, K i j ≤ U i j)
    {ys : List Plot} (good : ∀ y ∈ ys, y.b.good ∧ 0 ≤ y.l) (i : Axis) :
    Major (regular (merge ys (fun y => Floe.discard T g v y.b y.l y.u))) (billAt K i)
      ((v:ℝ)*(Arch.Directed.cost U i (panels Native.table g (ys.map parcel)) : ℝ)) := by
  induction ys with
  | nil =>
    simp only [Arch.Directed.cost,TinyNative.Delta.Directed.quote,List.map_nil,panels,Fjord.board,
      List.flatMap_nil,List.sum_nil,Rat.cast_zero,mul_zero]
    exact Major.none (by simp [regular,merge])
  | cons y ys ih =>
    have e (a b : List Vane.Pane) : Arch.Directed.cost U i (a++b) = Arch.Directed.cost U i a + Arch.Directed.cost U i b := by
      simp [Arch.Directed.cost,TinyNative.Delta.Directed.quote]
    rw [panels,Fjord.board,List.map_cons,List.map_cons,List.flatMap_cons,loss_eq,e,Rat.cast_add,mul_add,merge_cons]
    refine (glowSingle h d hu (good y (List.mem_cons_self ..)).1 y.l y.u (good y (List.mem_cons_self ..)).2 i).pair
      (ih (fun z hz => good z (List.mem_cons_of_mem _ hz))) ?_
    rintro x ⟨hx,hR⟩
    exact hx.elim (fun q => Or.inl ⟨q,hR⟩) (fun q => Or.inr ⟨q,hR⟩)

theorem glowLoss {g : Base} {T : Tilt} {U : Cells} {K : Bank.Rates} {P : Route}
    (h : Setup g T) {v : ℚ} (d : Dilation g T v) (hu : ∀ i j, K i j ≤ U i j) (ok : usable P = true) (i : Axis) :
    Major (regular (Floe.omitted T g v P)) (billAt K i)
      ((v:ℝ)*(Arch.Directed.cost U i (lossesAll g P) : ℝ)) := by
  rw [lossesAll,corridors_eq]
  exact glowMerged h d hu (fun _ hy => ⟨(plots_ok ok hy).1,(plots_ok ok hy).2.1⟩) i

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

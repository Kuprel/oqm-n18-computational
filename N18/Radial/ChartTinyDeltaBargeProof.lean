import N18.Radial.ChartTinyDeltaBarge
import N18.Radial.ChartFirstInlandPuntProof
import N18.Radial.ChartTinyArchFineFront

namespace N18.Radial.TinyNative.Delta.Barge
open N18.Radial.Fast N18.Radial.Fast.ShortProduct Quick
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch

set_option maxRecDepth 8000
set_option maxHeartbeats 900000

theorem nums_at (r : Factor) (q : ℚ) (a : Arc) (k e : Word) (j : Fin 3) :
    (nums r q a k e).get j =
      min (Glint.weight r q j * Mast.amount (Glint.source r q j) a k e (Glint.index r j))
        (Mast.amount Shade.flat a k e j) := by
  have hf (j : Fin 3) : Mast.amount Shade.flat a k e j = Mast.amount Shade.flat a k e 0 := by
    simp only [Mast.amount,factorCost,Shade.flat,Bool.false_eq_true,↓reduceIte]
  rw [hf j]
  fin_cases j
  · change min (Punt.value (Mast.top r a k e 0)) (Punt.value (Mast.top Shade.flat a k e 0)) = _
    simp [Punt.value_eq,Mast.top_eq,Glint.weight,Glint.special,Glint.source,Glint.index]
  · change min (if r.use then q/2 * Punt.value (Mast.top (Glint.shift r q) a k e 2)
      else Punt.value (Mast.top r a k e 1)) (Punt.value (Mast.top Shade.flat a k e 0)) = _
    by_cases h : r.use <;>
      simp [Punt.value_eq,Mast.top_eq,Glint.weight,Glint.special,Glint.source,Glint.index,h]
  change min (Punt.value (Mast.top r a k e 2)) (Punt.value (Mast.top Shade.flat a k e 0)) = _
  simp [Punt.value_eq,Mast.top_eq,Glint.weight,Glint.special,Glint.source,Glint.index]

theorem nums_eq (r : Factor) (q : ℚ) (a : Arc) (k : Word) (L : ℚ) :
    nums r q a k (encode L) = Vector.ofFn fun j =>
      min ((Glint.amounts r q a k L).get j) ((Outline.amounts Shade.flat a k L).get j) := by
  have h (j : Fin 3) : (nums r q a k (encode L)).get j =
      min ((Glint.amounts r q a k L).get j) ((Outline.amounts Shade.flat a k L).get j) := by
    rw [nums_at,Glint.amounts,Outline.amounts,get_ofFn,get_ofFn]
    rfl
  apply Vector.ext
  intro j hj
  have hv := h ⟨j,hj⟩
  exact hv.trans (get_ofFn (fun i => min ((Glint.amounts r q a k L).get i) ((Outline.amounts Shade.flat a k L).get i)) ⟨j,hj⟩).symm

theorem sheet_eq (F : Outline.Family) (g : Base) (b : BandData) (l u : ℚ) (P : Position) :
    sheet (Punt.family F) g b l u P = Sky.sheet F g b l u P := by
  simp only [sheet,Punt.line_eq,Punt.sample_eq,Punt.angle,nums_eq,Punt.value_eq,
    Bolt.mul_eq,ShortProduct.mul_eq,Word.subB_eq,Sky.sheet,Position.weights,Position.angle,
    Glint.ratios]

theorem loss_eq (F : Outline.Family) (g : Base) :
    loss (Punt.family F) g (Fjord.stretch g) = Floe.fineLoss F g := by
  funext t
  simp only [loss,Strata.position_eq,sheet_eq,Floe.fineLoss]
  rfl

theorem prepay_eq (x : Directed.Wind) (a : Base) (ts : List Sky.Tile) :
    prepay x.desk.nodes x.raw a ts = Floe.fineFront x a ts := by
  simp only [prepay,loss_eq,Floe.fineFront,Moor.front,Directed.Wind.withRow,
    List.flatMap_map,Floe.stretchTile_eq]

end N18.Radial.TinyNative.Delta.Barge

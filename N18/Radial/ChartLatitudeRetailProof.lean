import N18.Radial.ChartLatitudeRetail
import N18.Radial.ChartMidLaurelProof
import N18.Radial.ChartFirstGridPricing

namespace N18.Radial.Fast.ShortProduct.Retail

open Refine
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem price_eq (s : Bool) (x y : Corners) : price s (clip x) (clip y) = Charges.price s x y := by
  simp only [price,clip,active,Charges.price,Charges.active,precalc,Fast.save4_ok]
  rfl

def raw (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) :
    Joint.Material → Piece :=
  if flag then
    let x := Fused.project A F.p
    let u := Fused.nearbyX x r
    let home := Shortcuts.first F.first x A.z F.p.u
    let side := Shortcuts.second F.next u
    let d := Fused.motion F y p u
    fun a =>
      let B := side a.around
      let V := Fused.bounds B F.B.z F.B.u
      ⟨home a.origin,V.v,Fused.tensor d B V⟩
  else
    fun a => clip (Joint.stage true F false A r y p a)

theorem raw_eq (F : Frame) (flag : Bool) (A : Anchor) (r y p : Word) (a : Joint.Material) :
    raw F flag A r y p a = clip (Joint.stage true F flag A r y p a) := by
  cases flag
  · rfl
  · simp only [raw,Joint.stage,Banks.ceiling,if_true,clip,Shortcuts.precalc_diag,
      Shortcuts.first_eq,Shortcuts.second_eq]

theorem stage_eq (F : Frame) (L : Line) (flag : Bool) (v r y p : Word) (a : Joint.Material) :
    stage (ByRow.ready F L) (Bolt.mul r r).half F flag (L.anchor v) r y p (Couplet.openBook a) =
      clip (Joint.stage true F flag (L.anchor v) r y p a) := by
  rw [← raw_eq]
  cases flag
  · rfl
  · simp only [stage,raw,if_true,Couplet.material,Laurel.motion_eq,Radical.motion_eq,ByRow.motion_eq,
      Canopy.first_eq,Trunk.first_eq,Couplet.first_eq,Trunk.second_eq,Square.normal_eq,
      Radical.near_eq,Radical.normal_eq,Cascade.tensor_eq]
    rfl

theorem right2 {α : Type} (f : Bool → α) : (save2 f).t = f true := rfl
theorem left2 {α : Type} (f : Bool → α) : (save2 f).f = f false := rfl

theorem vertex_eq (U : RowFrame) (J : Two Joint.Material) (K : Two Bool) (y ny : Word)
    (C : Four (Int × Enclosure)) (h : U.R.top = true) :
    vertex (ByRow.table U) U (Couplet.prepare J) K y ny = Joint.totals U J K C y ny := by
  simp only [vertex,Joint.totals,h,if_true,Joint.entries,ByRow.table,Couplet.prepare,Fast.save2_ok,
    right2,left2,stage_eq,price_eq]

theorem fields_eq {r : Fin 13 → ℕ} {c : ℕ} (D : Board r c) (A : Input) (b t : Word)
    (J : Two Joint.Material) :
    fields D A b t (Couplet.prepare J) = Joint.fields D A b t true J := by
  simp only [fields,Joint.fields,RouteCache.prepare_eq,Square.normal_eq,Radical.normal_eq]
  apply congrArg keep
  funext i
  apply congrArg cache
  funext j
  apply congrArg cache
  funext k
  rw [vertex_eq _ _ _ _ _ (RouteCache.prepaid ((A.sweeps.get i).row true (((D.table.get i).get j).line b t) (A.sizes.get i)).freeze.R) rfl]

end N18.Radial.Fast.ShortProduct.Retail

import N18.Radial.ChartMidSky
import N18.Radial.ChartMidOutlineHat

namespace N18.Radial.TinyNative.Delta.Sky
open N18.Radial.TinyNative.Delta.Directed Quick

theorem slim_block (F : Outline.Family) (g : Base) (b : BandData) (l u : ℚ) (L : Beam) :
    slim g b (sweepAt g b l u) l u (L.block (Outline.mask F g b l u (sweepAt g b l u)) l u) =
      Lumen.replace g b l u (L.block (Outline.mask F g b l u (sweepAt g b l u)) l u) := rfl

theorem replaced (F : Outline.Family) (g : Base) (b : BandData) (f l u : ℚ) (L : Beam) :
    (let P := if f = l then sweepAt g b l u else sweepAt g b f u
     slim g b P f u (L.block (Outline.mask F g b f u P) f u)) =
      Lumen.replace g b f u (L.block (if f = l then Outline.mask F g b l u (sweepAt g b l u)
        else Outline.mask F g b f u (sweepAt g b f u)) f u) := by
  by_cases h : f = l
  · subst f
    simp only [↓reduceIte,slim_block]
  · simp only [h,↓reduceIte,slim_block]

theorem retain_eq (D : Key → Node) (r : Rates) (g : Base) (p : Pair)
    (pair : Forge.Settings × Forge.Settings) (F : Outline.Family) (y : Parcel) :
    retain D r g p pair F (tile g y) =
      Lumen.slim g y.b y.l y.u (Breeze.retain D r g p pair F y.b y.l y.u) := by
  have hp : project g y.b.a.lon (y.b.shift y.l y.u) = sweepAt g y.b y.l y.u := rfl
  by_cases h : y.b.north
  · simp only [tile,retain,Lumen.slim,Breeze.retain,firstY,h,↓reduceIte,hp,
      List.map_cons,List.map_nil,slim_block]
  · simp only [tile,retain,Lumen.slim,Breeze.retain,firstY,h,Bool.false_eq_true,↓reduceIte,hp,
      ← Forge.ridge_eq]
    split
    · simp only [List.map_cons,List.map_nil,replaced]
    · rfl

theorem finish_eq (x : Desk) (p : Pair) (ts : List Parcel) :
    finish x p (board x.frame ts) = Lumen.stock x p ts := by
  simp only [finish,board,List.flatMap_map,retain_eq,Lumen.stock]

theorem stock_eq (x : Desk) (p : Pair) (ts : List Parcel) :
    stock x p ts = Lumen.stock x p ts := finish_eq x p ts

theorem caps_eq (D : Key → Node) (g : Base) (b : BandData) (l u : ℚ) (P : Position) :
    Outline.sample (Outline.line (Outline.family D) b.k.straight b.b) (rat P.z.a) (rat P.z.b) =
      (P.mask D g b l u).caps := congrArg Envelope.caps (Outline.mask_eq D g b l u P)

theorem sheet_eq (D : Key → Node) (g : Base) (b : BandData) (l u : ℚ) :
    sheet (Outline.family D) g b l u (sweepAt g b l u) = Shade.sheet D g b l u := by
  simp only [sheet,caps_eq D g b l u,Shade.sheet,Glint.sheet]
  rfl

theorem choose_eq (D : Key → Node) (g : Base) (b : BandData) (l u f : ℚ) :
    sheet (Outline.family D) g b l f
      (if f = u then sweepAt g b l u else sweepAt g b l f) = Shade.sheet D g b l f := by
  by_cases h : f = u
  · subst f
    simp only [↓reduceIte,sheet_eq]
  · simp only [h,↓reduceIte,sheet_eq]

theorem loss_eq (D : Key → Node) (g : Base) (y : Parcel) :
    loss (Outline.family D) g (tile g y) = Shade.loss D g y.b y.l y.u := by
  have hp : project g y.b.a.lon (y.b.shift y.l y.u) = sweepAt g y.b y.l y.u := rfl
  by_cases h : y.b.north <;>
    simp only [tile,loss,Shade.loss,firstY,h,Bool.false_eq_true,↓reduceIte,hp,← Forge.ridge_eq,choose_eq]

theorem prepare_eq (x : Wind) (ts : List Parcel) :
    prepare x (board x.desk.frame ts) = Shade.prepay x ts := by
  simp only [prepare,board,List.flatMap_map,loss_eq,Shade.prepay,Shade.panels]

theorem prepay_eq (x : Wind) (ts : List Parcel) :
    prepay x ts = Shade.prepay x ts := prepare_eq x ts

end N18.Radial.TinyNative.Delta.Sky

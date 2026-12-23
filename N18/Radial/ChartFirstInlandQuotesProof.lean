import N18.Radial.ChartFirstInlandQuotes
import N18.Radial.ChartFirstFusedFieldProof
import N18.Radial.ChartFirstShortReadProof
import N18.Radial.ChartMidFeesProof

namespace N18.Radial.TinyNative.Delta.Quick.Quotes
open N18.Radial.Fast
open N18.Radial.Fast.ShortProduct

set_option maxHeartbeats 900000

theorem toll_eq : toll = Forge.toll := by
  funext r g pair b x P e
  simp only [toll,Forge.toll,quote,Forge.quote,mix,Forge.mix,Forge.scanAt,read,Forge.read,
    blend,Forge.Blend.use,Fused.query_eq,ShortProduct.query_eq,Fused.scan_eq,Fused.acc_eq,
    Bolt.mul_eq,ShortProduct.mul_eq,Word.sumB_eq,Word.oppB_eq,Word.subB_eq]

theorem retain_eq : retain = Outline.retain := by
  funext D r g p t pair F b l u
  simp only [retain,Outline.retain,toll_eq]

theorem stockFor_eq (x : Desk) (p : Values) (ts : List Parcel) :
    stockFor x p ts = Quick.stockFor x p ts := by
  rw [← Outline.stockFor_eq]
  simp only [stockFor,Outline.stockFor,retain_eq]

end N18.Radial.TinyNative.Delta.Quick.Quotes

namespace N18.Radial.TinyNative.Delta.Quick.Strata
open N18.Radial.Fast
open N18.Radial.Fast.ShortProduct

set_option maxHeartbeats 900000

theorem position_eq (g : Base) (b : BandData) (l u : ℚ) (w : Word) :
    position g (prepare g b l u) w = project g w (b.shift l u) := by
  simp only [position,prepare,project,Fused.acc_eq,Bolt.mul_eq,ShortProduct.mul_eq,
    Word.sumB_eq,Word.subB_eq]

theorem retain_eq (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (b : BandData) (l u : ℚ) :
    retain D r g p t pair F (Fees.fixed g) (prepare g b l u) b l u =
      Quotes.retain D r g p t pair F b l u := by
  simp only [retain,position_eq,Quotes.retain]
  rfl

theorem flat {α β γ : Type} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap f).flatMap g = xs.flatMap fun x => (f x).flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem partition_eq (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (a : Corridor) :
    partition D r g p t pair F (Fees.fixed g) a =
      (strip a).flatMap fun y => Quotes.retain D r g p t pair F y.b y.l y.u := by
  have h (s : Fence) (w : Arc) :
      retain D r g p t pair F (Fees.fixed g)
        (prepare g ⟨a.k,a.b,a.pos,arc 0 0⟩ s.l s.u) ⟨a.k,a.b,a.pos,w⟩ s.l s.u =
      Quotes.retain D r g p t pair F ⟨a.k,a.b,a.pos,w⟩ s.l s.u :=
    retain_eq D r g p t pair F ⟨a.k,a.b,a.pos,w⟩ s.l s.u
  simp only [partition,strip,flat,List.flatMap_map,h]

theorem stockFor_eq (x : Desk) (p : Values) :
    stockFor x p = Quick.stockFor x p (precompute x) := by
  rw [← Quotes.stockFor_eq]
  simp only [stockFor,Quotes.stockFor,precompute,flat]
  apply congrArg (List.map Outline.pack)
  apply congrArg (fun f : Corridor → List Block => x.lanes.flatMap f)
  funext a
  exact partition_eq ..

end N18.Radial.TinyNative.Delta.Quick.Strata

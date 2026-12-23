import N18.Radial.ChartMidStock
import N18.Radial.ChartMidTickProof

namespace N18.Radial.TinyNative.Delta.Quick.Forge
open N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem chargesAt_eq (w : Values) (q : Weights) (i : Key) :
    chargesAt (Ticks.table w) w q i = q.price (w.get i) := by
  simp only [chargesAt]
  split
  · next h =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    simp only [Ticks.table,get_ofFn,Ticks.top_eq,Ticks.exactAt_eq a,Ticks.exactAt_eq b]
  · rfl

theorem debit_eq (D : Key → Node) (e : Envelope) (w : Values) (l : ℚ) :
    debit (Ticks.table w) D e w l = Delta.debit D e w l := by
  simp only [debit,chargesAt_eq,Delta.debit,radial,Envelope.upper,List.map_map,Function.comp_def]

theorem read_eq (p : TinyNative.Slopes) (k : Kind) (x z u e : Word) :
    read p k (scanAt k x e) z u e = Cap.slope p k x z u e := by
  cases h : k.straight <;> simp only [read,scanAt,Cap.slope,h,Bool.false_eq_true,↓reduceIte]

theorem use_eq (m : ℤ) (p q : Word) : (blend m).use p q = Cap.corner m p q := by
  simp only [Blend.use,blend,Cap.corner]

theorem mix_eq (r : Rates) (g : Base) (k : Kind) (x z e : Word) (a : Bool) :
    mix r (settings r g a) k x z e =
      let i := (Word.one.add ((g.c.flip a).prod g.t)).positive
      let u := (g.c.add (g.t.flip a)).prod i
      let m := (Word.one.sub (g.c.prod r.d)).prod i
      Cap.mix (r.p.pick k) (r.q.pick k) k x z u e m := by
  simp only [mix,read_eq,settings,use_eq,Cap.mix]

theorem choice_eq (r : Rates) (g : Base) (a : Bool) :
    (if a then (sheets r g).1 else (sheets r g).2) = settings r g a := by
  cases a <;> rfl

theorem quote_eq (r : Rates) (g : Base) (b : BandData) (x z : Word) (e a : Bool) :
    quote r g (sheets r g) b x z e a = quoteAt r g b x z e a := by
  have h : (settings r g a).i = (Word.one.add ((g.c.flip a).prod g.t)).positive := rfl
  simp only [quote,choice_eq,mix_eq,h,quoteAt]

theorem toll_eq (r : Rates) (g : Base) (b : BandData) (l u : ℚ) (e : Bool) :
    toll r g (sheets r g) b (b.shift l u) (sweepAt g b l u) e = Delta.toll r g b l u e := by
  simp only [toll,quote_eq,Delta.toll,sweepAt]

theorem mask_eq (D : Key → Node) (g : Base) (b : BandData) (l u f : ℚ) :
    (if f = l then (sweepAt g b l u).mask D g b l u else exposure D g b f u) =
      exposure D g b f u := by
  split
  · next e => rw [e]; rfl
  · rfl

theorem ridge_eq (g : Base) (b : BandData) (l u : ℚ) :
    ridge g b (b.shift l u) (sweepAt g b l u) = Delta.ridge g b l u := rfl

theorem retain_eq (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (b : BandData) (l u : ℚ) :
    retain D r g p (Ticks.table p) (sheets r g) b l u = Delta.retain D r g p b l u := by
  have h : project g b.a.lon (b.shift l u) = sweepAt g b l u := rfl
  simp only [retain,h,mask_eq,toll_eq,ridge_eq,debit_eq,Delta.retain,assess,lead,follow]

theorem stockFor_eq (x : Desk) (p : Values) (ts : List Parcel) :
    stockFor x p ts = Quick.stockFor x p ts := by
  simp only [stockFor,retain_eq,Quick.stockFor]

end N18.Radial.TinyNative.Delta.Quick.Forge

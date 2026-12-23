import N18.Radial.ChartFirstInlandPairedRates
import N18.Radial.ChartFirstInlandTogetherProof

namespace N18.Radial.TinyNative.Delta.Quick.PairedRates
open N18.Radial.Fast N18.Radial.Fast.ShortProduct

set_option maxHeartbeats 1000000

theorem pick_eq (r : Rates) (k : Kind) :
    pick (prepare r) k = pair (r.p.pick k) (r.q.pick k) := by cases k <;> rfl

theorem read_eq (p q : TinyNative.Slopes) (k : Kind) (s : Scan) (z u e : Word) :
    read (pair p q) k s z u e =
      (Quotes.read p k s z u e,Quotes.read q k s z u e) := by
  simp only [read,pair,Together.query_eq,Quotes.read]
  split_ifs <;> rfl

theorem mix_eq (r : Rates) (d : Forge.Settings) (k : Kind) (x z e : Word) :
    mix (prepare r) d k x z e = Quotes.mix r d k x z e := by
  simp only [mix,pick_eq,read_eq,Quotes.mix]

theorem quote_eq (r : Rates) (g : Base) (v : Forge.Settings × Forge.Settings) (b : BandData)
    (x z : Word) (e a : Bool) :
    quote (prepare r) g v b x z e a = Quotes.quote r g v b x z e a := by
  simp only [quote,mix_eq,Quotes.quote]

theorem toll_eq (r : Rates) (g : Base) (v : Forge.Settings × Forge.Settings) (b : BandData)
    (x : Word) (P : Position) (e : Bool) :
    toll (prepare r) g v b x P e = Quotes.toll r g v b x P e := by
  simp only [toll,quote_eq,Quotes.toll]

theorem retain_eq (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (v : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (q : Word) (s : Strata.View) (b : BandData) (l u : Rat) :
    retain D (prepare r) g p t v F q s b l u = Strata.retain D r g p t v F q s b l u := by
  simp only [retain,toll_eq,Strata.retain]

theorem partition_eq (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (v : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (q : Word) (a : Corridor) :
    partition D (prepare r) g p t v F q a = Strata.partition D r g p t v F q a := by
  simp only [partition,retain_eq,Strata.partition]

theorem stock_eq (x : Desk) (p : Values) :
    stock (prepare x.rates) x p = Strata.stockFor x p := by
  have h : ∀ a, partition x.nodes (prepare x.rates) x.frame p (Ticks.table p)
      (Forge.sheets x.rates x.frame) (Outline.family x.nodes) (Fees.fixed x.frame) a =
    Strata.partition x.nodes x.rates x.frame p (Ticks.table p)
      (Forge.sheets x.rates x.frame) (Outline.family x.nodes) (Fees.fixed x.frame) a :=
    fun a => partition_eq ..
  simp only [stock,Strata.stockFor,funext h]

end N18.Radial.TinyNative.Delta.Quick.PairedRates

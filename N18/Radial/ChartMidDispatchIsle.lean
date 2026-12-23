import N18.Radial.ChartMidDispatchSpur

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Panel Note row square Corner)
open Forest (Trees)
open Terrace (baseLine)
open Streaming (Bin empty)
open Signal (neg pos)
open Reach (Rules Limit)

variable {r : Fin 13 → Nat} {c : Nat}

@[inline] def sample (k m : Nat) (x y : @& Corner) : Corner :=
  {x with t := Turn.segment k m x.t y.t, f := Turn.segment k m x.f y.f}

def pick (k m : Nat) (x y : @& Panel) : Panel :=
  Two.mk (Two.mk (sample k m x.t.t y.t.t) (sample k m x.t.f y.t.f))
    (Two.mk (sample k m x.f.t y.f.t) (sample k m x.f.f y.f.f))

structure Batch where
  choice : Limit
  tree : Terrace.Tree
  floor : Floor
  a : Panel
  b : Panel

structure Stock where
  cold : Bin
  hot : Array Batch

@[inline] def ok (P : @& PriceRows.Table 1) (a b : Bool) (x : @& Corner) :=
  Till.less P (Till.note x 1 (Pith.bill a b x)) 0

def ready (P : @& PriceRows.Table 1) (q : @& Panel) :=
  let a := !(neg q false)
  let b := !(neg q true)
  (a || b) && ok P a b q.f.f && ok P a b q.f.t &&
    ok P a b q.t.f && ok P a b q.t.t

def dormant (x y : @& Panel) :=
  !(pos x false || pos x true || pos y false || pos y true)

def fixed (P : @& PriceRows.Table 1) (t : @& Batch) :=
  dormant t.a t.b || ready P (Border.shared t.a t.b)

def feed (P : @& PriceRows.Table 1) (t : Batch) (b : Stock) : Stock :=
  if fixed P t then
    let q := Border.shared t.a t.b
    ⟨LocalSplit.cover t.choice.z P 0 t.tree t.floor q b.cold,b.hot⟩
  else ⟨b.cold,b.hot.push t⟩

@[noinline] def stock (R : Rules) (P : PriceRows.Table 1) (T : Depot.Roots r c) (F : Trees r)
    (Z : Test r c) (Y : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    let E := row T Y i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let d := Posting.ground H i W
      let shared := (F.get i).get j
      Fin.foldl c (fun D k =>
        allFour (fun L g =>
          let z := R.atPair g
          let u : Limit := ⟨z.z,min z.depth Z.depth⟩
          feed P ⟨u,shared,baseLine (g.1 && g.2) d,square i A j k g,square i E j k g⟩ L) D) C) B)
    (⟨empty,#[]⟩ : Stock)

def process (P : @& PriceRows.Table 1) (k m : Nat) (B : Bin) (t : @& Batch) :=
  LocalSplit.cover t.choice.z P t.choice.depth t.tree t.floor (pick k m t.a t.b) B

@[noinline] def load (P : PriceRows.Table 1) (k m : Nat) (b : Stock) :=
  b.hot.foldl (process P k m) b.cold

end N18.Radial.Fast.Refine.Latitude.Isle

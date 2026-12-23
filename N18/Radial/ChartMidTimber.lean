import N18.Radial.ChartMidRail

namespace N18.Radial.Fast.Refine.Latitude.Timber

open PriceRows (Block)

@[inline] def avg (x y : UInt64) := (x+y+1) / 2

def average (x y : @& Block) : Block :=
  ⟨avg x.a y.a,avg x.b y.b,avg x.c y.c,avg x.d y.d,avg x.e y.e,avg x.f y.f,true⟩

def unpack (v : @& Block) (i : Slot) : Int :=
  let t := if i.1 then
    if i.2.val = 0 then v.a else if i.2.val = 1 then v.b else v.c
  else if i.2.val = 0 then v.d else if i.2.val = 1 then v.e else v.f
  t.toNat

def Low (x : UInt64) := x.toNat < 140737488355328

def Bounded (v : Block) := Low v.a ∧ Low v.b ∧ Low v.c ∧ Low v.d ∧ Low v.e ∧ Low v.f

theorem word_low {x : Int} (h : PackedCost.fits x = true) : Low (Limb.word x) := by
  have e : 0 ≤ x ∧ x < 140737488355328 := of_decide_eq_true h
  change x.toNat % 18446744073709551616 < 140737488355328
  omega

theorem bounded_row {f : Slot → Int} {v : Block} (e : v = PriceRows.row f)
    (h : v.valid = true) : Bounded v := by
  subst v
  simp only [PriceRows.row,PriceRows.pack,PriceRows.allowed,Bool.and_eq_true] at h
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := h
  exact ⟨word_low a,word_low b,word_low c,word_low d,word_low e,word_low f⟩

theorem avg_nat {x y : UInt64} (a : Low x) (b : Low y) :
    (avg x y).toNat = (x.toNat+y.toNat+1)/2 := by
  unfold Low at a b
  simp only [avg,UInt64.toNat_div,UInt64.toNat_add]
  change ((x.toNat+y.toNat)%18446744073709551616+1)%18446744073709551616/2 = _
  omega

theorem avg_low {x y : UInt64} (a : Low x) (b : Low y) : Low (avg x y) := by
  rw [Low,avg_nat a b]
  unfold Low at a b
  omega

theorem bounded_avg {x y : Block} (hx : Bounded x) (hy : Bounded y) : Bounded (average x y) := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨u,v,w,q,r,s⟩ := hy
  exact ⟨avg_low a u,avg_low b v,avg_low c w,avg_low d q,avg_low e r,avg_low f s⟩

theorem word_back (x : UInt64) : Limb.word x.toNat = x := by simp [Limb.word]

theorem fit {x : UInt64} (h : Low x) : PackedCost.fits x.toNat = true := by
  unfold Low at h
  apply decide_eq_true
  omega

theorem roundtrip {v : Block} (h : Bounded v) (e : v.valid = true) :
    PriceRows.row (unpack v) = v := by
  cases v with
  | mk a b c d e f ok =>
    change ok = true at e
    subst ok
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
    change PriceRows.pack a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat = _
    simp only [PriceRows.pack,PriceRows.allowed,word_back,fit ha,fit hb,fit hc,fit hd,fit he,fit hf]
    rfl

end N18.Radial.Fast.Refine.Latitude.Timber

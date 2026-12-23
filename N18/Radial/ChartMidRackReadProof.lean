import N18.Radial.ChartMidRackTable
import N18.Radial.ChartMidRackBounds

namespace N18.Radial.Fast.ShortProduct.Rack

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem read_eq (s : Bool) (l : Lookup) (t : Library) (p q : Banks.Octet Word)
    (hp : (pack s t p).valid = true) (hq : (pack s t q).valid = true) (hl : good l = true) :
    read l (pack s t p) (pack s t q) = Banks.read s l t p q := by
  simp only [pack,Bool.and_eq_true] at hp hq
  have a := box_eq s t.val.base p.v₀ q.v₀ hp.1.1.1 hq.1.1.1
  have b := box_eq s t.val.dest p.v₁ q.v₁ hp.1.1.2 hq.1.1.2
  have c := box_eq s t.dx.base p.x₀ q.x₀ hp.1.2.1 hq.1.2.1
  have d := box_eq s t.dx.dest p.x₁ q.x₁ hp.1.2.2 hq.1.2.2
  have e := box_eq s t.dxx.base p.xx₀ q.xx₀ hp.2.1.1 hq.2.1.1
  have f := box_eq s t.dxx.dest p.xx₁ q.xx₁ hp.2.1.2 hq.2.1.2
  have g := box_eq s t.dc p.c q.c hp.2.2.1 hq.2.2.1
  have h := box_eq s t.dcx p.cx q.cx hp.2.2.2 hq.2.2.2
  simp only [read,Banks.read,pack,a.1,b.1,c.1,d.1,e.1,f.1,g.1,h.1,
    mix_eq l _ _ hl a.2 b.2,mix_eq l _ _ hl c.2 d.2,mix_eq l _ _ hl e.2 f.2,Lanes.acc_eq]

theorem collect_eq (s : Bool) (l : Lookup) (t : Triple Library) (p q : Banks.Deck)
    (hp : ready (lay s t p) = true) (hq : ready (lay s t q) = true) (hl : good l = true) :
    collect l (lay s t p) (lay s t q) = Banks.collect s l t p q := by
  simp only [ready,lay,Bool.and_eq_true] at hp hq
  simp only [collect,Banks.collect,lay,read_eq s l _ _ _ hp.1.1 hq.1.1 hl,
    read_eq s l _ _ _ hp.1.2 hq.1.2 hl,read_eq s l _ _ _ hp.2 hq.2 hl]

end N18.Radial.Fast.ShortProduct.Rack

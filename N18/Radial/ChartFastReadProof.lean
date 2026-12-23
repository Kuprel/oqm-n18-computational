import N18.Radial.ChartFastRead
import N18.Radial.ChartFastTreeProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


def encodeDuo (t : Series.Duo) : Duo := ⟨encodeTable t.base,encodeTable t.dest⟩

def encodeLibrary (t : Series.Library) : Library :=
  ⟨encodeDuo t.val,encodeDuo t.dx,encodeDuo t.dxx,encodeTable t.dc,encodeTable t.dcx⟩

def encodeTriple (t : Series.Triple Series.Library) : Triple Library :=
  ⟨encodeLibrary t.base,encodeLibrary t.lat,encodeLibrary t.axis⟩

def Values.see (v : Values) : Series.Values := ⟨v.mix.interval,v.dest.interval⟩

def Partials.see (p : Partials) : Series.Partials Interval :=
  ⟨p.v.interval,p.x.interval,p.xx.interval,p.c.interval,p.cx.interval,p.w.interval,p.wx.interval⟩

def Triple.see (p : Triple Partials) : Series.Triple (Series.Partials Interval) :=
  ⟨p.base.see,p.lat.see,p.axis.see⟩

variable (d c w x : Word)

theorem ends_ok (p q : Word) (n : ℤ) :
    ((ends d (Word.point n) w).apply p q).interval =
    Series.corner d.interval n w.interval p.interval q.interval := by
  simp only [ends,Ends.apply,Word.add_ok,Word.prod_ok,Word.sub_ok,Word.one_ok,Word.point_ok]
  rfl

@[simp] theorem readPair_ok (t : Series.Duo) (f : Bool) :
    (readPair (encodeDuo t) (lookup d c w x) f).see =
    t.lookup f d.interval c.interval w.interval x.interval := by
  simp only [readPair,lookup,encodeDuo,Values.see,Word.hull_ok,ends_ok,Word.a_ok,Word.b_ok,
    query_ok,Series.Duo.lookup,Series.span]

theorem mix_ok (t : Values) : t.mix.interval = t.see.mix := rfl
theorem dest_ok (t : Values) : t.dest.interval = t.see.dest := rfl

@[simp] theorem adjust_ok (t : Series.Table) (v : Values) :
    ((lookup d c w x).adjust (encodeTable t) v).interval =
      Series.adjust t v.see w.interval x.interval := by
  simp only [Lookup.adjust,Word.add_ok,Word.prod_ok,lookup,query_ok,dest_ok,Series.adjust]

@[simp] theorem read_ok (t : Series.Library) :
    ((encodeLibrary t).read (lookup d c w x)).see =
    t.read d.interval c.interval w.interval x.interval := by
  simp only [Library.read, encodeLibrary, Partials.see, mix_ok, dest_ok, adjust_ok,
    readPair_ok, Series.Library.read]

@[simp] theorem sample_ok (t : Series.Triple Series.Library) :
    ((encodeTriple t).sample (lookup d c w x)).see =
    t.sample d.interval c.interval w.interval x.interval := by
  simp only [Triple.sample,encodeTriple,Triple.see,read_ok,Series.Triple.sample]

@[simp] theorem bounds_ok (p : Triple Partials) (z u : Word) :
    (p.bounds z u).see = p.see.bounds z.interval u.interval := by
  simp only [Triple.bounds,Partials.see,Triple.hull,Word.add_ok,Word.prod_ok,
    Series.Triple.bounds,Triple.see,Series.Triple.hull]

theorem value_ok (t : Series.Triple Series.Library) (z u : Word) :
    ((encodeTriple t).value (lookup d c w x) z u).interval =
      let e (a : Series.Library) :=
        (a.val.lookup true d.interval c.interval w.interval x.interval).mix
      ((e t.base).add (z.interval.mul (e t.lat))).add (u.interval.mul (e t.axis)) := by
  simp only [Triple.value,encodeTriple,encodeLibrary,Word.add_ok,Word.prod_ok,mix_ok,readPair_ok]

end N18.Radial.Fast

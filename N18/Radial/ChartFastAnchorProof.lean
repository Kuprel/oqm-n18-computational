import N18.Radial.ChartFastAnchor
import N18.Radial.ChartFastReadProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


def Sizes.see (s : Sizes) : Series.Sizes :=
  ⟨s.c.interval,s.θ.interval,s.α.interval,s.φ.interval⟩

def encodeSizes (s : Series.Sizes) : Sizes :=
  ⟨Word.encode s.c, Word.encode s.θ, Word.encode s.α, Word.encode s.φ⟩

def Anchor.see (A : Anchor) : Series.Anchor :=
  ⟨A.c.interval,A.t.interval,A.z.interval,A.l.interval,A.y.interval⟩

def encodeAnchor (A : Series.Anchor) : Anchor :=
  ⟨Word.encode A.c,Word.encode A.t,Word.encode A.z,Word.encode A.l,Word.encode A.y⟩

def Band.see (B : Band) : Series.Band :=
  ⟨B.w.see,B.c.interval,B.t.interval,B.z.interval,B.l.interval,B.y.interval,B.r.interval,
    B.p.interval,B.g.interval,B.ig.interval,B.inv.interval,B.u.interval,B.H.interval,B.x.interval⟩

@[simp] theorem sizes_ok (s : Series.Sizes) : (encodeSizes s).see = s := by
  simp [Sizes.see,encodeSizes]

@[simp] theorem anchor_ok (A : Series.Anchor) : (encodeAnchor A).see = A := by
  simp [Anchor.see,encodeAnchor]

@[simp] theorem gate_ok (i j : Pair) (v : Word) :
    (gate i j v).interval = Interval.gate i j v.interval := by
  rw [gate,Interval.gate]
  split
  · rfl
  · exact Word.zero_ok

variable (A : Anchor) (W : Sizes) (a : Bool)

@[simp] theorem dc_ok (i : Pair) :
    (W.dc i).interval = W.see.dc i := gate_ok _ _ _

@[simp] theorem dt_ok (i : Pair) :
    (W.dt i).interval = W.see.dt i := gate_ok _ _ _

@[simp] theorem da_ok (i : Pair) :
    (W.da i).interval = W.see.da i := gate_ok _ _ _

@[simp] theorem dp_ok (i : Pair) :
    (W.dp i).interval = W.see.dp i := gate_ok _ _ _

@[simp] theorem travel_ok : W.travel.interval = W.see.travel := by
  simp only [Sizes.travel,Word.pack_ok,Word.a_ok,Word.b_ok,Word.scale_ok,Word.add_ok,Word.point_ok]
  rfl

@[simp] theorem wide_ok : (A.wide W).see = A.see.wide W.see := by
  simp [Anchor.wide,Anchor.see,Series.Anchor.wide,Sizes.see]

@[simp] theorem inv_ok : (A.inv a).interval = A.see.inv a := by
  simp [Anchor.inv,Series.Anchor.inv,Anchor.see]

@[simp] theorem u_ok : (A.attitude a).u.interval = A.see.U a := by
  simp [Anchor.attitude,Series.Anchor.U,Anchor.see]

@[simp] theorem h_ok : (A.attitude a).H.interval = A.see.H a := by
  simp [Anchor.attitude,Series.Anchor.H,Series.Anchor.G,Series.Anchor.R,Anchor.see]

@[simp] theorem r_ok : (A.attitude a).r.interval = A.see.R := by
  simp [Anchor.attitude,Series.Anchor.R,Anchor.see]

@[simp] theorem project_ok : (A.project (A.attitude a)).interval = A.see.X a := by
  simp [Anchor.project,Series.Anchor.X,Anchor.see]

@[simp] theorem reach_ok : (A.reach W).interval = A.see.reach W.see := by
  have e : (A.wide W).l.interval = (A.see.wide W.see).l := congrArg Series.Anchor.l (wide_ok A W)
  simp only [Anchor.reach, Word.add_ok, Word.prod_ok, Word.sqrt0_ok,Word.point_ok,
    Word.b_ok, e, travel_ok]
  rfl

@[simp] theorem band_ok :
    (A.band W a (A.attitude a) (A.project (A.attitude a)) (A.reach W)).see =
      A.see.band W.see a := by
  simp only [Anchor.band,Band.see,inv_ok,wide_ok,r_ok,u_ok,h_ok,project_ok,reach_ok,
    Word.near_ok, Word.clamp_ok,Word.point_ok,Word.b_ok,Word.normal_ok,Word.positive_ok,
    Word.add_ok,Word.prod_ok,Word.half_ok,travel_ok]
  simp only [Series.Anchor.band,Series.Anchor.nearX,Series.Anchor.nearU,Series.Anchor.nearH,
    Series.Anchor.cosine,Series.Anchor.sine,Series.Anchor.P,Series.Anchor.G,Anchor.wide,
    Series.Anchor.wide,Anchor.see,Sizes.see,Word.clamp_ok,Word.near_ok,Word.b_ok,Word.point_ok]

end N18.Radial.Fast

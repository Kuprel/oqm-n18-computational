import N18.Radial.ChartFastGeometry
import N18.Radial.ChartFastBandProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart.Fixed


def Enclosure.see (E : Enclosure) : Series.Enclosure :=
  ⟨E.v.interval,fun i => (E.g i).interval,fun i j => (E.h i j).interval⟩

namespace Geometry
variable (G : Geometry) (B : Triple Partials) (P : Partials) (i j : Pair)

theorem grad_ok : (G.grad B P i).interval = G.see.grad B.see P.see i := by
  simp only [grad,movement,rate,Word.add_ok,Word.prod_ok,Series.Geometry.grad,
    Series.Geometry.movement,Series.Geometry.rate,Triple.see,Partials.see,Geometry.see]

theorem hess_ok : (G.hess B P i j).interval = G.see.hess B.see P.see i j := by
  simp only [hess,slope,extra,rate,Word.add_ok,Word.prod_ok,Series.Geometry.hess,
    Series.Geometry.slope,Series.Geometry.extra,Series.Geometry.rate,
    Triple.see,Partials.see,Geometry.see]

theorem realize :
    (Enclosure.mk P.v (G.grad B P) (G.hess B P)).see =
    Series.Enclosure.mk P.see.v (G.see.grad B.see P.see) (G.see.hess B.see P.see) := by
  simp only [Enclosure.see,grad_ok,hess_ok]
  rfl

theorem bound_ok (t : Series.Triple Series.Library) (d : Word) :
    (G.bound (encodeTriple t) (lookup d G.c G.w G.x)).see = G.see.bound t d.interval := by
  simp only [bound,realize,bounds_ok,sample_ok,Series.Geometry.bound]
  rfl

end Geometry

variable (A : Anchor) (W : Sizes) (a : Bool) (d : Word) (t : Series.Triple Series.Library)

def fullSample := sample A W a d (A.attitude a) (A.reach W)

@[simp] theorem vertex_value :
    ((fullSample A W a d).value (encodeTriple t) A.z).interval =
      A.see.value a t d.interval := by
  simp only [fullSample,Sample.value,sample,value_ok,Word.flip_ok,project_ok,u_ok]
  rfl

@[simp] theorem near_bound :
    ((fullSample A W a d).bound (encodeTriple t)).see =
    ((A.see.band W.see a).geometry a).bound t d.interval := by
  simp only [fullSample,Sample.bound,sample,Geometry.bound_ok,geometry_ok,band_ok]

end N18.Radial.Fast

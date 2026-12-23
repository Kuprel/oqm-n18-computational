import N18.Radial.ChartSeriesBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


namespace Enclosure
variable {E T : Enclosure} {F G : Jet} {x : Point}


def zero : Enclosure := ⟨block 0,fun _ => block 0,fun _ _ => block 0⟩

def add (E T : Enclosure) : Enclosure where
  v := E.v.add T.v
  g i := (E.g i).add (T.g i)
  h i j := (E.h i j).add (T.h i j)

def signed (E : Enclosure) (b : Bool) : Enclosure :=
  if b then E else ⟨E.v.opp,fun i => (E.g i).opp,fun i j => (E.h i j).opp⟩

def sub (E T : Enclosure) := E.add (T.signed false)

def hull (E T : Enclosure) : Enclosure where
  v := E.v.hull T.v
  g i := (E.g i).hull (T.g i)
  h i j := (E.h i j).hull (T.h i j)

theorem zero_ok (z : Point) : zero.Holds (Jet.const 0) z := by
  have h : (block 0).Holds 0 := by exact_mod_cast block_ok 0
  exact ⟨h,fun _ => h,fun _ _ => h⟩

theorem Holds.add (a : E.Holds F x) (b : T.Holds G x) :
    (E.add T).Holds (F.add G) x :=
  ⟨a.v.add b.v,fun i => (a.g i).add (b.g i),fun i j => (a.h i j).add (b.h i j)⟩

theorem Holds.signed (a : E.Holds F x) (b : Bool) :
    (E.signed b).Holds (F.scale (sign b)) x := by
  cases b <;> constructor
  · simpa only [Enclosure.signed,sign,Jet.scale,Bool.false_eq_true,if_false,neg_one_mul] using a.v.opp
  · intro i
    simpa only [Enclosure.signed,sign,Jet.scale,Bool.false_eq_true,if_false,neg_one_mul] using (a.g i).opp
  · intro i j
    simpa only [Enclosure.signed,sign,Jet.scale,Bool.false_eq_true,if_false,neg_one_mul] using (a.h i j).opp
  · simpa only [Enclosure.signed,sign,Jet.scale,if_true,one_mul] using a.v
  · intro i
    simpa only [Enclosure.signed,sign,Jet.scale,if_true,one_mul] using a.g i
  · intro i j
    simpa only [Enclosure.signed,sign,Jet.scale,if_true,one_mul] using a.h i j

theorem Holds.sub (a : E.Holds F x) (b : T.Holds G x) :
    (E.sub T).Holds (F.sub G) x := a.add (b.signed false)

theorem Holds.left (a : E.Holds F x) (S : Enclosure) : (E.hull S).Holds F x :=
  ⟨a.v.hull_left _,fun i => (a.g i).hull_left _,fun i j => (a.h i j).hull_left _⟩

theorem Holds.right (a : E.Holds F x) (S : Enclosure) : (S.hull E).Holds F x :=
  ⟨a.v.hull_right _,fun i => (a.g i).hull_right _,fun i j => (a.h i j).hull_right _⟩

end Enclosure
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball

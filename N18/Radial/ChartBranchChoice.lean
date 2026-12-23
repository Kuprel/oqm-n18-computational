import N18.Radial.ChartBranchBounds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


namespace Enclosure
variable {E T : Enclosure} {F G : Jet} {x : Point}


def positive (E : Enclosure) :=
  if E.v.b < 0 then zero else if E.v.a < 0 then E.hull zero else E

def Contains (E : Enclosure) (F : Jet) := ∀ x ∈ cube Pair, E.Holds F x

theorem Contains.positive (h : E.Contains F) (g : F.Active G) :
    E.positive.Contains G := by
  intro y hy
  rcases g with ⟨rfl,z,hz,b⟩|⟨rfl,z,hz,b⟩
  · have a : E.v.a < 0 := by
      by_contra! e
      exact b.not_ge (real_zero.ge.trans ((real_le e).trans (h _ hz).v.1))
    rw [Enclosure.positive,if_pos a]
    split
    · exact zero_ok y
    · exact (zero_ok y).right _
  · have a : ¬ E.v.b < 0 := by
      intro e
      have c : real E.v.b < 0 := div_neg_of_neg_of_pos (by exact_mod_cast e) unit_cast
      exact c.not_ge (b.trans (h _ hz).v.2)
    rw [Enclosure.positive,if_neg a]
    split
    · exact (h _ hy).left _
    · exact h _ hy

def demand (A : Bool → Enclosure) := (A true).positive.add (A false).positive

theorem demand_ok {A : Bool → Enclosure} {Y : Bool → Jet} (h : ∀ a, (A a).Contains (Y a))
    (g : Jet.selected Y G) : (demand A).Contains G := by
  obtain ⟨P,Q,l,r,rfl⟩ := g
  exact fun y hy => (((h true).positive l) y hy).add (((h false).positive r) y hy)

theorem residual_ok {A : Bool → Enclosure} {Y : Bool → Jet} (h : ∀ a, (A a).Contains (Y a))
    (i : E.Contains F) (g : Jet.residual Y F G) : ((demand A).sub E).Contains G := by
  obtain ⟨P,b,rfl⟩ := g
  exact fun y hy => (demand_ok h b y hy).sub (i y hy)

end Enclosure
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball

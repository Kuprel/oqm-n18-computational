import N18.Radial.ChartBranchLoss

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


namespace Enclosure
variable {E T : Enclosure} {F G : Jet} {x : Point}


def bill (A : Bool → Interval) := max 0 (A true).b + max 0 (A false).b

theorem bill_ok {A : Bool → Interval} {Y : Bool → Jet}
    (h : ∀ a, (A a).Holds ((Y a).val x)) : Jet.demand Y x ≤ real (bill A) := by
  rw [bill,real_add,real_max,real_max,real_zero]
  exact add_le_add (max_le_max le_rfl (h true).2) (max_le_max le_rfl (h false).2)

variable {A : Four → Bool → Enclosure} {Y : Bool → Jet}

def upperMatrix (A : Four → Bool → Enclosure) (k : Four) := (demand (A k)).room

theorem upper_valid (A : Four → Bool → Enclosure) : valid (upperMatrix A) :=
  fun _ => room_nn _

theorem upper_ok (h : ∀ k a, (A k a).Contains (Y a))
    (g : Jet.selected Y G) : Box.vertical (upperMatrix A) G := by
  intro k z hz i
  exact (demand_ok (h k) g z hz).diagonal i

def net (A : Four → Bool → Enclosure) (I : Four → Enclosure) (k : Four) :=
  (demand (A k)).sub (I k)

def lowerMatrix (A : Four → Bool → Enclosure) (I : Four → Enclosure) (k : Four) :=
  (net A I k).room

def lowerLimit (A : Four → Bool → Enclosure) (I : Four → Enclosure) (k : Four) :=
  real (net A I k).limit

theorem lower_valid (A : Four → Bool → Enclosure) (I : Four → Enclosure) :
    valid (lowerMatrix A I) := fun _ => room_nn _

theorem lower_ok (h : ∀ k a, (A k a).Contains (Y a)) {I : Four → Enclosure}
    (hI : ∀ k, (I k).Contains F) (g : Jet.residual Y F G) :
    bounded (lowerMatrix A I) (lowerLimit A I) G :=
  ⟨fun k _ hz => (residual_ok (h k) (hI k) g _ hz).full,
    fun k => (residual_ok (h k) (hI k) g).rate⟩

end Enclosure
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball

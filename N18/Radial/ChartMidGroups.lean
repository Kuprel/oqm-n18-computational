import N18.Radial.ChartMidOuter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Chord

variable {E : Set Table} {a b : ℕ} (hE : MeasurableSet E)
    (hm : NorthSize.q (northTag ⁻¹' E) ∈ Icc (massAt a) (massAt b))

include hE hm

def TwoRows (p : Bool) (a b : ℕ) (ks : List ℕ) :=
  Run false p a b 0 500 ks ∧
  Run false p a b 30000 500 ks

theorem TwoRows.valid {p : Bool} {ks : List ℕ} (h : TwoRows p a b ks) :
    Curvature.TwoNodes (reading false p E) ks := by
  obtain ⟨h0,h1⟩ := h
  exact ⟨by simpa only [Nat.cast_ofNat] using h0.nodes hE hm at_zero,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_two⟩

def FourRows (p : Bool) (a b : ℕ) (ks : List ℕ) :=
  Run false p a b 0 860 ks ∧
  Run false p a b 15000 950 ks ∧
  Run false p a b 30000 1080 ks ∧
  Run false p a b 45000 1250 ks

theorem FourRows.valid {p : Bool} {ks : List ℕ} (h : FourRows p a b ks) :
    Curvature.FourNodes (reading false p E) ks := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  exact ⟨by simpa only [Nat.cast_ofNat] using h0.nodes hE hm at_zero,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_one,
    by simpa only [Nat.cast_ofNat] using h2.nodes hE hm at_two,
    by simpa only [Nat.cast_ofNat] using h3.nodes hE hm at_three⟩

def FineRows (p : Bool) (a b : ℕ) (ks : List ℕ) :=
  Run false p a b 0 1800 ks ∧
  Run false p a b 15000 2050 ks ∧
  Run false p a b 30000 2300 ks ∧
  Run false p a b 45000 2600 ks ∧
  Run false p a b 60000 4000 ks

theorem FineRows.valid {p : Bool} {ks : List ℕ} (h : FineRows p a b ks) :
    Curvature.FineNodes (reading false p E) ks := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  exact ⟨by simpa only [Nat.cast_ofNat] using h0.nodes hE hm at_zero,
    by simpa only [Nat.cast_ofNat] using h1.nodes hE hm at_one,
    by simpa only [Nat.cast_ofNat] using h2.nodes hE hm at_two,
    by simpa only [Nat.cast_ofNat] using h3.nodes hE hm at_three,
    by simpa only [Nat.cast_ofNat] using h4.nodes hE hm at_four⟩


def RimRows (a b : ℕ) :=
  Rim a b 0 4000 ((990000,23000)::pole0) ∧
  Rim a b 15000 7500 ((990000,14400)::pole1) ∧
  Rim a b 30000 6200 ((990000,12500)::pole2) ∧
  Rim a b 45000 6200 ((990000,11200)::pole3) ∧
  Rim a b 60000 7000 ((990000,10700)::pole4)

theorem RimRows.valid (h : RimRows a b) :
    Curvature.PoleNodes (reading false true E) := by
  obtain ⟨u,v,w,x,y⟩ := h
  exact ⟨by simpa only [Nat.cast_ofNat] using u.nodes hE hm at_zero,
    by simpa only [Nat.cast_ofNat] using v.nodes hE hm at_one,
    by simpa only [Nat.cast_ofNat] using w.nodes hE hm at_two,
    by simpa only [Nat.cast_ofNat] using x.nodes hE hm at_three,
    by simpa only [Nat.cast_ofNat] using y.nodes hE hm at_four⟩

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

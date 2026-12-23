import N18.Radial.ChartTinyArchPairVerify

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Range
open Cap.FastCheck Threshold
open N18.Interpolation.LabelLaw.Ball.Chart.First.Inland.Endpoint (endpoint_le between)

def edge (u : ℚ) := board outerPairs (u / (7/100)) (u / (7/100))

def trio (v : Range) := Paired.trio Native.table (lowPairs.map (Pole.Native.entry true))
  (outerPairs.map (Pole.Native.entry false)) (v.c₁/(7/100)) (v.c₂/(7/100))

def pairDesk (v : Range) (w : Paired.Bounds) (P : Route) :=
  Desk.mk (TinyNative.stash Native.table).val w.full.read (TinyNative.stash Pole.tariff).val
    (TinyNative.stash Wing.capacity).val v.baseFrame v.books (corridors P)

def duo (v : Range) (P : Route) (a : Values) (n m : ℕ) (z : Values) :=
  let w := v.trio
  Paired.check (v.pairDesk w P) w.low.read w.high.read a n m z

theorem duo_eq (v : Range) (P : Route) (a : Values) (n m : ℕ) (z : Values) :
    v.duo P a n m z = Paired.check (boardDesk v.kernel v.baseFrame v.books P)
      (edge v.c₁) (edge v.c₂) a n m z := by
  simp only [duo,pairDesk,Native.stash_eq,boardDesk]; rfl

def paired (v : Range) (credit : Values) (P : Route) (n m : ℕ) (z : Values) :=
  usable P && (decide (0 ≤ v.c₁ ∧ v.c₂ ≤ 7/100) && v.duo P credit n m z)

set_option maxHeartbeats 1600000

theorem paired_paid {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 107/200) (ht : t ∈ Icc (0:ℝ) 1)
    {v : Range} {P : Route} {n m : ℕ} {z : Values}
    {credit : Values} (h : v.paired credit P n m z = true)
    (hc : bias p ∈ Icc (v.c₁:ℝ) v.c₂) (hb : t ∈ Icc (v.t₁:ℝ) v.t₂)
    (hi : v.pole = true ↔ 99/100 ≤ t) {E : Set Frame} (he : Shape E) :
    Bridge.paid hp hq ht E := by
  obtain ⟨ok,h⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨cs,h⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨c₀,c₁⟩ := of_decide_eq_true cs
  let Q := Scenario.outer hp ht hq
  have hr : Bridge.t p ∈ Icc ((v.c₁/(7/100):ℚ):ℝ) ((v.c₂/(7/100):ℚ):ℝ) := by
    unfold bias at hc
    rw [Bridge.t]; push_cast
    constructor <;> linarith only [hc.1,hc.2]
  have hi₀ : ((v.c₁/(7/100):ℚ):ℝ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Rat.cast_nonneg.mpr (div_nonneg c₀ (by norm_num)),?_⟩
    exact hr.1.trans (Bridge.bounds hp hq).2
  have hi₁ : ((v.c₂/(7/100):ℚ):ℝ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨(Bridge.bounds hp hq).1.trans hr.2,?_⟩
    exact_mod_cast (div_le_one (show (0:ℚ) < 7/100 by norm_num)).mpr c₁
  rw [duo_eq] at h
  have single (c : ℚ) (e : c = v.c₁ ∨ c = v.c₂)
      (hc' : ((c/(7/100):ℚ):ℝ) ∈ Icc (0:ℝ) 1) :
      meets ((c/(7/100):ℚ):ℝ) outerPairs (Bridge.needed hp hq (tilt t ht)) E := by
    have upper : ∀ i j, Bank.both ((c/(7/100):ℚ):ℝ) outerPairs i j ≤ actual (edge c) i j :=
      bound_ok outerPairs ⟨le_rfl,le_rfl⟩
    have hn := Bank.both_nn hc' ((Bool.and_eq_true _ _).mp outer_check).1
    have leK : ∀ i j, actual (edge c) i j ≤ actual (v.kernel) i j :=
      endpoint_le outerPairs (e.imp (fun h => by rw [h]) (fun h => by rw [h]))
    obtain ⟨hs,hf⟩ := Fleet.pair_verify (Q := Q) (v.setup hc hb) (v.prepared hp hq ht hi) ok
      (fun i j => (hn i j).trans (upper i j)) ((Bridge.needed_covariant hp hq).meas _)
      (e.imp (congrArg edge) (congrArg edge)) leK h
    exact by_trim known_wide hc' ((Bool.and_eq_true _ _).mp outer_check).1 hs upper
      ((Bridge.needed_covariant hp hq).meas _) (Bridge.needed_int hp hq _) hf he
  exact Bridge.paid_of_meets he.1 (between hr (single _ (Or.inl rfl) hi₀) (single _ (Or.inr rfl) hi₁))

end Range
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball

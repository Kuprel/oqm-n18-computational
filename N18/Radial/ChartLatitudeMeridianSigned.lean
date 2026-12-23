import N18.Radial.ChartMidMeridianSignedPack
import N18.Radial.ChartLatitudeDawn

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.SignedPack
open Tiny.Focus Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack RoutePack


open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian Joint Joint.Signed
set_option maxHeartbeats 1400000

theorem wholeRegion {P : PatchBox} {ss : List Fence} {W : Walk}
    {tune : Boost} {ws : List Lantern.Tariff} {ns : List ℕ}
    {a b i k : ℕ} (hP : P = ⟨a/1000000,b/1000000,i/1000000,k/1000000⟩)
    (hl : b < 990000)
    (hc : fly P ss W tune ws ns = true)
    (hf : Sharing.Ready P ws) :
    Latitude.Dawn.Done a b i k := by
  intro p t E hp h ht z x he
  have hi : t < 99/100 := by
    have e : (b:ℝ) < 990000 := by exact_mod_cast hl
    have g := z.1.2
    unfold Mesh.rad at g
    linarith
  refine Joint.Signed.proved hc hf hp h ht hi ?_ ?_ he
  · rw [hP]
    simpa only [Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using x
  rw [hP]
  simpa only [Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using z.1

variable {x y a b n s : ℕ} {ns : List ℕ} {ts : List Stamp} {rows : List FareRow}

theorem wholePiece (hv : ∀ q ∈ rows, FareRow.valid q)
    (h : trial rows (matrix a b).read (board (matrix a b).read) x y a b n ts s ns = true) :
    Latitude.Dawn.Done x y a b := by
  obtain ⟨t,hf⟩ := proofAt_eq (x:=x) (y:=y) (a:=a) (b:=b) (ts:=ts) (s:=s) (ns:=ns)
  simp only [trial,Bool.and_eq_true,hf] at h
  exact wholeRegion (P := patch x y a b) rfl (of_decide_eq_true h.1.1)
    h.2 (LanternPack.ready hv h.1.2)

theorem wholeOk (hv : ∀ q ∈ rows, FareRow.valid q) (n s : ℕ) (ns : List ℕ) (us : List Section)
    (h : run rows x y a b n s ns us = true) : Latitude.Dawn.Done x y a b := by
  unfold run at h
  induction us generalizing x with
  | nil => simp [along] at h
  | cons u us ih =>
    rw [along,Bool.and_eq_true] at h
    obtain ⟨hc,h⟩ := h
    have p : Latitude.Dawn.Done x u.stop a b := wholePiece hv hc
    split at h
    · rw [← of_decide_eq_true h]
      exact @p
    intro p₀ t E hp hq ht hr hu he
    exact Latitude.Dawn.above (b := u.stop) p (ih h) hp hq ht hr hu he

end Chart.First.Inland.SignedPack
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartMidMeridianParkCache

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Park
open Pole Chart.Tiny.Focus.Ledger Shore



def matrix (P : PatchBox) := (priceKernel (frameOf P)).read
def board (U : TinyNative.Cells) := Mint.board (TinyNative.stash Pole.tariff).val U

def stage (P : PatchBox) (d : Plan) (t : Boost) (ws : List Lantern.Tariff) :=
  prepare (board (matrix P)) (frameOf P).baseFrame (First.Inland.Arch.books (frameOf P)) d t.n ws

def send (P R : PatchBox) (d : Plan) (t : Boost) (n : ℕ) (xs : List Lantern.Tariff) (s : Store) :=
  let U := matrix R
  finish (board U) U (frameOf R).baseFrame (First.Inland.Arch.books (frameOf P))
    d t.level n s xs

def within (P R : PatchBox) :=
  decide (P.lo ≤ R.lo ∧ R.hi ≤ P.hi ∧ P.small ≤ R.small ∧ R.large ≤ P.large)

theorem ratios {p : ℝ} {P : PatchBox} (hb : bias p ∈ Icc (P.small:ℝ) P.large) :
    interpolation p ∈ Icc ((P.small/(3/50):ℚ):ℝ) ((P.large/(3/50):ℚ):ℝ) := by
  unfold bias at hb
  rw [interpolation]
  push_cast
  constructor <;> linarith only [hb.1,hb.2]

theorem proved {P R : PatchBox} {ss : List Fence} {W : Walk}
    {tune : Boost} {ws xs : List Lantern.Tariff} {n : ℕ}
    (hc : send P R (plan ss W) tune n xs (stage P (plan ss W) tune ws) = true)
    (hv : (plan ss W).valid = true) (hi : within P R = true)
    (hs : xs ⊆ ws) (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    (hf : Sharing.Ready R xs)
    {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : t < 99/100)
    (hb : bias p ∈ Icc (R.small:ℝ) R.large)
    (hy : t ∈ Icc (R.lo:ℝ) R.hi)
    {E : Set Frame} (hE : Shape E) : Offers.paid hp hq ht E := by
  let Q := Scenario.inner hp ht hq
  have hr := ratios (P := R) hb
  obtain ⟨hx,hu,hc₀,hc₁⟩ := of_decide_eq_true hi
  have hbp : bias p ∈ Icc (P.small:ℝ) P.large :=
    ⟨(Rat.cast_le.mpr hc₀).trans hb.1,hb.2.trans (Rat.cast_le.mpr hc₁)⟩
  have hyp : t ∈ Icc (P.lo:ℝ) P.hi :=
    ⟨(Rat.cast_le.mpr hx).trans hy.1,hy.2.trans (Rat.cast_le.mpr hu)⟩
  have hbox : R.contains Q.T := ⟨hy,hb⟩
  have ht' : Q.T.t < 1 := show t < 1 from by linarith
  obtain ⟨w,listed,free⟩ := hf.1 Q.T hbox ht' _ (parameter_bounds hp hq) hr
  have hpol : (frameOf P).pole = true ↔ 99/100 ≤ t := by simp [frameOf,hl.not_ge]
  simp only [send,stage,board,Native.stash_eq,finish_eq] at hc
  exact paid hp hq ht ((frameOf P).setup hbp hyp) ((frameOf R).setup hb hy)
    (First.Inland.Arch.prepared _ hp hq ht hpol)
    hv (by change Q.T.k ≤ ((1:ℚ):ℝ); rw [Rat.cast_one]; exact Q.T.k_le)
    (limit_inside Q.T) free (Arch.Directed.bound_ok highPairs (ratios (P := P) hbp))
    (Arch.Directed.bound_ok highPairs hr) hs listed off hc hE

end Grid.Joint.Park

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

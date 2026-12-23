import N18.Radial.ChartMidMeridianPactCache
import N18.Radial.ChartMidMeridianParkPaidAt

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 260000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Pledge
open Pole Chart.Tiny.Focus.Ledger Shore Park



def send (P R : PatchBox) (d : Plan) (t : Boost) (n : ℕ) (xs : List Lantern.Tariff) (s : Park.Store) :=
  let U := Park.matrix R
  Pledge.finish (Park.board U) U (frameOf R).baseFrame (First.Inland.Arch.books (frameOf P))
    d t.level n s xs

theorem proved {P R : PatchBox} {ss : List Fence} {W : Walk}
    {tune : Boost} {ws xs : List Lantern.Tariff} {n : ℕ}
    (hc : Pledge.send P R (plan ss W) tune n xs (Park.stage P (plan ss W) tune ws) = true)
    (hv : (plan ss W).valid = true) (hi : Park.within P R = true)
    (hs : xs ⊆ ws) (off : ∀ v ∈ ws, ∀ i, Tiny.partner i → v i = 0)
    (hf : Sharing.Ready R xs)
    {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : t < 99/100)
    (hb : bias p ∈ Icc (R.small:ℝ) R.large)
    (hy : t ∈ Icc (R.lo:ℝ) R.hi)
    {E : Set Frame} (hE : Shape E) : Offers.paid hp hq ht E := by
  let Q := Scenario.inner hp ht hq
  have hr := Park.ratios (P := R) hb
  obtain ⟨hx,hu,hc₀,hc₁⟩ := of_decide_eq_true hi
  have hbp : bias p ∈ Icc (P.small:ℝ) P.large :=
    ⟨(Rat.cast_le.mpr hc₀).trans hb.1,hb.2.trans (Rat.cast_le.mpr hc₁)⟩
  have hyp : t ∈ Icc (P.lo:ℝ) P.hi :=
    ⟨(Rat.cast_le.mpr hx).trans hy.1,hy.2.trans (Rat.cast_le.mpr hu)⟩
  have hbox : R.contains Q.T := ⟨hy,hb⟩
  have ht' : Q.T.t < 1 := show t < 1 from by linarith
  obtain ⟨w,listed,free⟩ := hf.1 Q.T hbox ht' _ (parameter_bounds hp hq) hr
  have hpol : (frameOf P).pole = true ↔ 99/100 ≤ t := by simp [frameOf,hl.not_ge]
  simp only [Pledge.send,Park.stage,Park.board,Native.stash_eq,Pledge.finish_eq] at hc
  exact Pledge.paid hp hq ht ((frameOf P).setup hbp hyp) ((frameOf R).setup hb hy)
    (First.Inland.Arch.prepared _ hp hq ht hpol)
    hv (by change Q.T.k ≤ ((1:ℚ):ℝ); rw [Rat.cast_one]; exact Q.T.k_le)
    (limit_inside Q.T) free (Arch.Directed.bound_ok highPairs (Park.ratios (P := P) hbp))
    (Arch.Directed.bound_ok highPairs hr) hs listed off hc hE

end Grid.Joint.Pledge

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

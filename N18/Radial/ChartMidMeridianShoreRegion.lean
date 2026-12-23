import N18.Radial.ChartMidMeridianShorePaid
import N18.Radial.ChartMidMeridianLanternRegion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Shore
open Pole Chart.Tiny.Focus.Ledger


def sweep (v : Arch.Range) (d : Plan) (tune : Boost) (ws : List Lantern.Tariff) (ns : List ℕ) :=
  let D := (TinyNative.stash Native.table).val
  let b := Sail.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let U := priceKernel v
  let bank := Mint.board (TinyNative.stash Pole.tariff).val U.read
  let s := FastMint.loop bank (TinyNative.stash Wing.capacity).val (Sail.cache D v.baseFrame b)
    (fun _ => 0) 0
  resume bank U.read v.baseFrame (First.Inland.Arch.books v) tune.n d.u d.ss tune.level ns s ws

def fly (P : Ledger.PatchBox) (ss : List Fence) (W : Walk)
    (tune : Boost) (ws : List Lantern.Tariff) (ns : List ℕ) :=
  (plan ss W).valid && sweep (frameOf P) (plan ss W) tune ws ns

theorem sweep_eq (v : Arch.Range) (d : Plan) (tune : Boost) (ws : List Lantern.Tariff) (ns : List ℕ) :
    sweep v d tune ws ns =
      accept (Arch.Directed.rawAt highPairs (v.c₁/(3/50)) (v.c₂/(3/50)))
        v.baseFrame (First.Inland.Arch.books v) d tune ws ns := by
  simp only [sweep,Sail.cache_eq,Sail.build_eq,Travel.build,Sky.build,Travel.book_eq,
    ← sky_eq,priceKernel,Native.stash_eq,← build_eq,accept,stored,Arch.Directed.rawAt]

theorem proved {P : PatchBox} {ss : List Fence} {W : Walk}
    {tune : Boost} {ws : List Lantern.Tariff} {ns : List ℕ}
    (hc : fly P ss W tune ws ns = true)
    (hf : Sharing.Ready P ws)
    {p t : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : t < 99/100)
    (hb : bias p ∈ Icc (P.small:ℝ) P.large)
    (hy : t ∈ Icc (P.lo:ℝ) P.hi)
    {E : Set Frame} (hE : Shape E) : Offers.paid hp hq ht E := by
  let Q := Scenario.inner hp ht hq
  have hr : interpolation p ∈ Icc ((P.small/(3/50):ℚ):ℝ) ((P.large/(3/50):ℚ):ℝ) := by
    unfold bias at hb
    rw [interpolation]; push_cast
    constructor <;> linarith only [hb.1,hb.2]
  have hbox : P.contains Q.T := ⟨hy,hb⟩
  have ht' : Q.T.t < 1 := show t < 1 from by linarith
  obtain ⟨w,listed,free⟩ := hf.1 Q.T hbox ht' _ (parameter_bounds hp hq) hr
  have hi : (frameOf P).pole = true ↔ 99/100 ≤ t := by simp [frameOf,hl.not_ge]
  rw [fly,Bool.and_eq_true,sweep_eq] at hc
  exact paid hp hq ht ((frameOf P).setup hb hy) (First.Inland.Arch.prepared _ hp hq ht hi)
    hc.1 (by change Q.T.k ≤ ((1:ℚ):ℝ); rw [Rat.cast_one]; exact Q.T.k_le)
    (limit_inside Q.T) free (Arch.Directed.bound_ok highPairs hr) listed hf.2 hc.2 hE

theorem region {P : PatchBox} {ss : List Fence} {W : Walk}
    {tune : Boost} {ws : List Lantern.Tariff} {ns : List ℕ}
    {a b i k : ℕ} (hP : P = ⟨a/1000000,b/1000000,i/1000000,k/1000000⟩)
    (hl : b < 990000)
    (hc : fly P ss W tune ws ns = true)
    (hf : Sharing.Ready P ws) :
    First.Inland.Area.Done a b i k := by
  intro p t E hp h ht z x he
  have hi : t < 99/100 := by
    have e : (b:ℝ) < 990000 := by exact_mod_cast hl
    have g := z.1.2
    unfold Mesh.rad at g
    linarith
  refine proved hc hf hp h.2 ht hi ?_ ?_ he
  · rw [hP]
    simpa only [Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using x
  rw [hP]
  simpa only [Mesh.rad,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using z.1

end Grid.Joint.Shore

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

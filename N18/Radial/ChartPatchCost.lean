import N18.Radial.ChartBranchRates

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


open Bank Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers


namespace Patchwork
open Fixed Fixed.Series Fixed.Series.Enclosure

variable (L : Layout) (u : Series.Cell) (v : L.Cells) {q : Ball.Data} {d : ℝ} {ps : List Patch}
    {P : Profile} (hq : Matches q P) (hd : d ≠ 0) (hb : u.bias.1 ≤ 70000 ∧ u.bias.2 ≤ 70000)

include hq hd hb

variable {A : Four → Bool → Enclosure} {B : Four → Bool → Interval} {m : Four → ℤ}
    (h : ∀ k a, (A k a).Contains (F L u v q d a))
    (hbv : ∀ k a, (B k a).Holds ((F L u v q d a).val (vertex k)))

include h hbv

theorem upper_cost (hm : ∀ k, bill (B k) + (Enclosure.demand (A k)).fine ≤ m k) :
    Upper (function L.grid (u.panel P d).surface v) (fun k => real (m k)) := by
  apply upper L u v hq hd hb (upper_valid A) (fun _ g => upper_ok h g)
  intro k
  have r := real_le (hm k)
  rw [real_add] at r
  exact (add_le_add (bill_ok (hbv k)) (fine_ok (Enclosure.demand (A k)))).trans r

theorem lower_cost (hp : ps.all matchPair = true)
    {M : Four → Enclosure} (hM : ∀ k, (M k).Contains (I L u v d ps))
    {R : Four → Interval} (hR : ∀ k, (R k).Holds ((I L u v d ps).val (vertex k)))
    {δ : ℤ} (hδ : ∀ x ∈ cube Pair, real δ ≤ (I L u v d ps).val x - Jet.demand (F L u v q d) x)
    (hm : ∀ k, m k ≤ (net A M k).bottom ((R k).a - bill (B k)) δ) :
    Lower (function L.grid ((u.panel P d).excess ps) v) (fun k => real (m k)) := by
  apply lower L u v hq hd hb hp (lower_valid A M) (r := lowerLimit A M)
    (fun _ g => lower_ok h hM g) hδ
  intro k
  apply bottom_ok (E := net A M k) _ (hm k)
  rw [real_sub]
  exact sub_le_sub (hR k).1 (bill_ok (hbv k))

end Patchwork
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball

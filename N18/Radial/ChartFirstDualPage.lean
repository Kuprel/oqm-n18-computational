import N18.Radial.ChartFirstDualCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Dual
open Pool


def capPage (η : ℚ) (c : ℕ) (S : Fast.Cache 13 Fast.Sweep)
    (J : Fast.Edges.Store) (M : Fast.Market) (a : Page) :=
  let L := Lattice.design a.mesh
  let D := Fast.fresh L
  let I := Fast.Input.mk S (Fast.cache fun i => Fast.encodeSizes (zero.sizes L i))
  let U := allowance D
  let v := Base.vertical L
  decide (0 < a.mesh) &&
    a.entries.all fun e => capAt (r:=L.rows) (k:=L.cols)
      η c a.mesh e.depth e.extra D U v I J M e.test

def polar (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ) (pages : List Page) :=
  let S := Fast.quick G B
  let J := Fast.Edges.load (S.get 0).source
  let M := Fast.formMarket (G.A c)
  decide (c ≤ 70000 ∧ Pay.resolution c ≤ G.d) && pages.all (capPage η c S J M)

theorem polar_ok (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ)
    (ts : List ℕ) (pages : List Page) (e : covers ts pages = true)
    (h : polar G B η c pages = true) : Pool.ForTilts G B η c ts := by
  intro t ht Y ps hg hu hp E ha hw
  have k := List.all_eq_true.mp e t ht
  have m : t ∈ labels pages := List.contains_iff_mem.mp k
  obtain ⟨a,ha',he⟩ := List.mem_flatMap.mp m
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  simp only [polar,Bool.and_eq_true,decide_eq_true_eq] at h
  have check := List.all_eq_true.mp h.2 a ha'
  simp only [capPage,Bool.and_eq_true,decide_eq_true_eq] at check
  have hit := List.all_eq_true.mp check.2 z hz
  have single : capGroup G B η c a.mesh z.depth z.extra [z.test] = true := by
    simp only [capGroup,input,Bool.and_eq_true,decide_eq_true_eq,List.all_cons,List.all_nil]
    exact ⟨⟨check.1,h.1⟩,hit,trivial⟩
  exact capGroup_ok G B η c a.mesh z.depth z.extra [z.test.t] [z.test] rfl single
    z.test.t (by simp) hg hu hp ha hw

end Dual

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

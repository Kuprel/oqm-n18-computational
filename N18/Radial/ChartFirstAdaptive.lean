import N18.Radial.ChartFirstQuickCheck

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Pool


/-- Pricing inputs at a single tilt. The mesh is shared by a page of tests,
while the level count, discount and refinement policy may vary per tilt. -/
structure Entry where
  depth : ℕ
  extra : Bool
  test : Fast.Test

structure Page where
  mesh : ℕ
  entries : List Entry

def testEntry (t n γ depth : ℕ) (extra : Bool) (code : String) : Entry :=
  ⟨depth,extra,priceTest t n γ code⟩

def labels (pages : List Page) :=
  pages.flatMap fun a => a.entries.map fun e => e.test.t

def covers (ts : List ℕ) (pages : List Page) :=
  let checked := labels pages
  ts.all (fun t => checked.contains t)

def pageAt (η : ℚ) (c : ℕ) (S : Fast.Cache 13 Fast.Sweep)
    (J : Fast.Edges.Store) (M : Fast.Market) (a : Page) :=
  let L := Lattice.design a.mesh
  let D := Fast.fresh L
  let I := Fast.Input.mk S (Fast.cache fun i => Fast.encodeSizes (zero.sizes L i))
  let U := allowance D
  let v := Base.vertical L
  decide (0 < a.mesh) &&
    a.entries.all fun e => quickAt (r:=L.rows) (k:=L.cols)
      η c a.mesh e.depth e.extra D U v I J M e.test

def adaptive (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ) (pages : List Page) :=
  let S := Fast.quick G B
  let J := Fast.Edges.load (S.get 0).source
  let M := Fast.formMarket (G.A c)
  decide (c ≤ 70000 ∧ Pay.resolution c ≤ G.d) && pages.all (pageAt η c S J M)

theorem adaptive_ok (G : Engine) (B : Series.Block) (η : ℚ) (c : ℕ)
    (ts : List ℕ) (pages : List Page) (e : covers ts pages = true)
    (h : adaptive G B η c pages = true) : Pool.ForTilts G B η c ts := by
  intro t ht Y ps hg hu hp E ha hw
  have k := List.all_eq_true.mp e t ht
  have m : t ∈ labels pages := List.contains_iff_mem.mp k
  obtain ⟨a,ha',he⟩ := List.mem_flatMap.mp m
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  simp only [adaptive,Bool.and_eq_true,decide_eq_true_eq] at h
  have check := List.all_eq_true.mp h.2 a ha'
  simp only [pageAt,Bool.and_eq_true,decide_eq_true_eq] at check
  have hit := List.all_eq_true.mp check.2 z hz
  have single : quickGroup G B η c a.mesh z.depth z.extra [z.test] = true := by
    simp only [quickGroup,input,Bool.and_eq_true,decide_eq_true_eq,List.all_cons,List.all_nil]
    exact ⟨⟨check.1,h.1⟩,hit,trivial⟩
  exact quickGroup_ok G B η c a.mesh z.depth z.extra [z.test.t] [z.test] rfl single
    z.test.t (by simp) hg hu hp ha hw

end Pool

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

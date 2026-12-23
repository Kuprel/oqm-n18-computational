import N18.Radial.ChartFirstNode
import N18.Radial.ChartFirstScore
import N18.Radial.ChartFastTests

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Batch Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


def input (G : Engine) (B : Series.Block) (L : Lattice.Layout) :=
  Fast.Input.mk (Fast.quick G B) (Fast.cache fun i => Fast.encodeSizes (zero.sizes L i))

theorem input_ok (G : Engine) (B : Series.Block) (L : Lattice.Layout) :
    input G B L = Fast.data L (G.formula B) zero := by
  rw [input,Fast.quick_ok,Fast.gathered_ok]
  rfl

variable (G : Engine) (B : Series.Block) (η : ℚ) (c s depth : ℕ) (extra : Bool)

def accept {r : Fin 13 → ℕ} {k : ℕ}
    (D : Fast.Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Fast.Cache 13 Fast.Word)
    (I : Fast.Input) (J : Fast.Edges.Store) (M : Fast.Market) (p : Fast.Test) :=
  match p.proof with
  | none => false
  | some T =>
    decide (p.t ≤ 1000000) &&
    scoreAt D U dy I J M (Fast.Word.encode (Pay.ratio c)) (Fast.Word.encode (Pay.ratio p.t))
      T.prior extra depth 45000 (Fast.Word.encode (Pay.ratio T.gamma)) (fits s 13500 T.gamma η)

def group (ps : List Fast.Test) :=
  let L := Lattice.design s
  let D := Fast.fresh L
  let I := input G B L
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let M := Fast.formMarket (G.A c)
  let U := allowance D
  decide (0 < s ∧ c ≤ 70000 ∧ Pay.resolution c ≤ G.d) &&
    ps.all (accept (r:=L.rows) (k:=L.cols) η c s depth extra D U (Base.vertical L) I J M)

def ForTilts (ts : List ℕ) :=
  ∀ t ∈ ts, Node G B η c t

theorem group_ok (ps : List Fast.Test) (h : group G B η c s depth extra ps = true) :
    ForTilts G B η c (ps.map Fast.Test.t) := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  simp only [group,Fast.fresh_ok,input_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hc,hr⟩,h⟩ := h
  have v := List.all_eq_true.mp h p hp
  unfold accept at v
  split at v
  · contradiction
  · rename_i T _
    rw [Bool.and_eq_true,decide_eq_true_eq] at v
    exact ⟨hc,hr,v.1,s,depth,T.levels,T.gamma,extra,T.prior,hs,v.2⟩

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball

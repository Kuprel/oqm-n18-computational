import N18.Radial.ChartFirstShared
import N18.Radial.ChartFirstTiersProof

namespace N18.Radial.Fast.Refine.Shared

open Pooled ByRule

variable {n k : ℕ} {r : Fin 13 → ℕ}

theorem atSide_get {q : ℕ} (f : Fin q → Neighbor) (j : Fin (q+1)) (b : Bool) (g : Pair) :
    (atSide absent f j b).get g = atSide 0 (fun i => (f i).get g) j b := by
  cases b <;> simp only [atSide,Bool.false_eq_true,if_false,if_true] <;> split <;> simp [Neighbor.get, absent]

theorem neighbor_eq (D : Pooled.Pattern r k) (i : Fin 13) (j : Fin (r i+1)) (p : Fin (k+1))
    (u v : Bool) (g : Pair) :
    (neighbor D i j p u v).get g =
      Pooled.atCorner 0 (fun x => Pooled.part D x u) (g,⟨i,j⟩,p) u v := by
  simp only [neighbor,atSide_get,Pooled.atCorner]
  rfl

theorem emit_eq (Z : Test r k) (D : Pooled.Pattern r k) (pay : Rule n)
    (B : Book n) (i : Fin 13) (j : Fin (r i+1)) (p : Fin (k+1)) :
    emit Z D pay B i j p =
      allFour (fun t g => ByRule.single Z D pay t (g,⟨i,j⟩,p)) B := by
  unfold emit
  apply congrArg (fun f => allFour f B)
  funext t g
  simp only [neighbor_eq,ByRule.single,Pooled.total,Pooled.spot,Spot.weight,best,
    ShortProduct.Target.product_eq,ShortProduct.mul_eq]
  rfl

theorem decideAt_eq (x y : Scores) (level : ℤ) (extra : Bool) :
    decideAt x y level extra = (x.cutting y level extra).isSome := by
  simp only [decideAt,Scores.cutting]
  cases (x.mixed || y.mixed)
  · cases (extra && x.need y level) <;>
      simp only [Bool.false_or,if_true,if_false,Bool.false_eq_true]
    · rfl
    · split_ifs <;> rfl
  · simp only [Bool.true_or,if_true]
    split_ifs <;> rfl

theorem splits_eq (Z : Test r k) (i : Fin 13) (j : Fin (r i)) :
    splits Z i j = decisions Z i j := by
  funext l
  simp only [splits,decisions,decideAt_eq]

theorem plan_eq (Z : Test r k) : plan Z = layout Z := by
  simp only [plan,layout,splits_eq]

theorem raw_eq (Z : Test r k) (pay : Rule n) :
    raw Z pay = ByRule.raw Z pay := by
  simp only [raw,ByRule.raw,plan_eq,emit_eq]
  rfl

theorem collect_eq (Z : Test r k) (pay : Rule n) :
    collect Z pay = ByRule.collect Z pay := by
  simp only [collect,ByRule.collect,shift,ByRule.shifted,raw_eq]

end N18.Radial.Fast.Refine.Shared

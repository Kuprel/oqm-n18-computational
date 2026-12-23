import N18.Radial.ChartMidCascadeTensor
import N18.Radial.ChartMidCascadeProof

namespace N18.Radial.Fast.ShortProduct.Cascade

open Refine

theorem planar_eq (d : Locked.Axis) (x xx v w : Word) :
    planar d x xx v w = Fused.bend2 d x xx v w := by
  simp only [planar,Fused.bend2,chain_eq,triple_eq,twice_eq]

theorem polar_eq (d : Sparse.Shift) (w : Bool) (B P : Partials) :
    polar d w B P = Fused.bend d w B P := by
  simp only [polar,Fused.bend,chain_eq,pair_eq,triple_eq,twice_eq]

theorem tensor_eq (d : Sparse.Motion) (B : Triple Partials) (P : Partials) :
    tensor d B P = Fused.tensor d B P := by
  simp only [tensor,Fused.tensor,planar_eq,polar_eq]
  rfl

end N18.Radial.Fast.ShortProduct.Cascade

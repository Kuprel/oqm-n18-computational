import N18.Radial.ChartMidSwiftProof
import N18.Radial.ChartMidSwiftLoop

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Swift
open Limb (Terms4 Prepared)

theorem step_eq (s t : Terms4) (x : Int64) : step s t x = Limb.step s t x := by
  simp only [step,Limb.step,plus_ok,times_ok]

theorem trace_eq (x : Int64) (t : List Terms4) (u v : Int64) :
    trace x t u v = Limb.trace x t u v := by
  induction t generalizing u v with
  | nil => rfl
  | cons s t ih =>
    simp only [trace,Limb.trace,step_eq,ih,times_ok,minus_ok,plus_ok]

theorem probe_eq (a b : Prepared) (x y : Circle) :
    probe a b x y = Limb.probe a b x y := by
  simp only [probe,point,feed,trace_eq,Limb.probe,Limb.Prepared.point,Limb.feed]

variable {n : Nat}

theorem sample_eq (a b : Prepared) (x y : Knots n Circle) :
    sampleGrid a b x y = Limb.sampleGrid a b x y := by
  simp only [sampleGrid,Limb.sampleGrid,probe_eq]

theorem matrix_eq (w : Cache n Int) (p : Grid n Packed) :
    matrix w p = Limb.matrix w p := by
  simp only [matrix,Limb.matrix,average,Limb.average,mean,Limb.mean,sum,Limb.sum,
    integrand,Limb.integrand,times_ok,plus_ok]

theorem tables_eq (a b : Prepared) (x y : Knots n Circle) (w : Cache n Int) (roles : Four Role) :
    tables a b x y w roles = Limb.tables a b x y w roles := by
  simp only [tables,Limb.tables,sample_eq,matrix_eq]

end Swift

end N18.Radial.MidCalc

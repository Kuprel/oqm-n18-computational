import N18.Radial.ChartMidSpecimen

namespace N18.Radial.MidCalc
open N18.Radial.Fast


@[inline] def sumI {n : Nat} (f : Fin n → Int) :=
  Fin.foldl n (fun a i => a + f i) 0

@[inline] def paired {n : Nat} (weights : Fin n → Int) (f : Fin n → Bool → Int) :=
  sumI (fun i => product (weights i) (f i true + f i false))

@[inline] def doubleMean {n : Nat} (weights : Fin n → Int)
    (f : Fin n → Bool → Fin n → Bool → Int) :=
  paired weights (fun i s => paired weights (f i s))

end N18.Radial.MidCalc

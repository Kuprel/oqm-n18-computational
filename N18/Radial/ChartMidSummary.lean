import N18.Radial.ChartMidTabulate

namespace N18.Radial.MidCalc
open N18.Radial.Fast


def midpoint9 (A B : Matrix9) : Matrix9 :=
  cache fun i => cache fun j => (get9 A i j + get9 B i j)/2

structure Summary where
  matrix : Matrix9
  low : Int
  high : Int

def Summary.join (X Y : Summary) : Summary :=
  ⟨midpoint9 X.matrix Y.matrix,min X.low Y.low,max X.high Y.high⟩

end N18.Radial.MidCalc

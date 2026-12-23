import N18.Harmonic.Span5
import N18.Harmonic.High5_0
import N18.Harmonic.High5_1
import N18.Harmonic.High5_2
import N18.Harmonic.High5_3
import N18.Harmonic.High5_4
import N18.Harmonic.High5_5
import N18.Harmonic.Low5_0
import N18.Harmonic.Low5_1
import N18.Harmonic.Low5_2
import N18.Harmonic.Low5_3
import N18.Harmonic.Low5_4
import N18.Harmonic.Low5_5

namespace N18.Harmonic

def data5 := batch5 levels5_0 levels5_1 levels5_2 levels5_3 levels5_4 levels5_5

theorem block5 : data5.check 170000 180000 = true :=
  span5
    levels5_0 levels5_1 levels5_2 levels5_3 levels5_4 levels5_5
    upper5_0 upper5_1 upper5_2 upper5_3 upper5_4 upper5_5
    lower5_0 lower5_1 lower5_2 lower5_3 lower5_4 lower5_5

#print axioms block5
end N18.Harmonic

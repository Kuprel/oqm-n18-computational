import N18.Harmonic.Span3
import N18.Harmonic.High3_0
import N18.Harmonic.High3_1
import N18.Harmonic.High3_2
import N18.Harmonic.High3_3
import N18.Harmonic.High3_4
import N18.Harmonic.Low3_0
import N18.Harmonic.Low3_1
import N18.Harmonic.Low3_2
import N18.Harmonic.Low3_3
import N18.Harmonic.Low3_4

namespace N18.Harmonic

def data3 := batch3 levels3_0 levels3_1 levels3_2 levels3_3 levels3_4

theorem block3 : data3.check 160000 165000 = true :=
  span3
    levels3_0 levels3_1 levels3_2 levels3_3 levels3_4
    upper3_0 upper3_1 upper3_2 upper3_3 upper3_4
    lower3_0 lower3_1 lower3_2 lower3_3 lower3_4

#print axioms block3
end N18.Harmonic

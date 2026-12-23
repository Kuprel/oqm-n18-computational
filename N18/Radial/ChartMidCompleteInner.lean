import N18.Radial.ChartMidRunIFirstB0
import N18.Radial.ChartMidRunIFirstB15000
import N18.Radial.ChartMidRunIFirstB30000
import N18.Radial.ChartMidRunIFirstB45000
import N18.Radial.ChartMidRunIFirstB60000
import N18.Radial.ChartMidRunIRim0
import N18.Radial.ChartMidRunIRim1
import N18.Radial.ChartMidRunIRim2
import N18.Radial.ChartMidRunIRim3
import N18.Radial.ChartMidRunIRim4
import N18.Radial.ChartMidRunISecondB0
import N18.Radial.ChartMidRunISecondB15000
import N18.Radial.ChartMidRunISecondB30000
import N18.Radial.ChartMidRunISecondB45000
import N18.Radial.ChartMidRunISecondBase
import N18.Radial.ChartMidRunISecondDense
import N18.Radial.ChartMidRunISecondOuter
import N18.Radial.ChartMidRunISecondEnd
import N18.Radial.ChartMidRunISecondHighB0
import N18.Radial.ChartMidRunISecondHighB15000
import N18.Radial.ChartMidRunISecondHighB30000
import N18.Radial.ChartMidRunISecondHighB45000
import N18.Radial.ChartMidRunISecondPeak
import N18.Radial.ChartMidRunIPolarB0
import N18.Radial.ChartMidRunIPolarB30000
import N18.Radial.ChartMidRunIPolarBand
import N18.Radial.ChartMidRunIPolarTip
import N18.Radial.ChartMidRunIQuarterB0
import N18.Radial.ChartMidRunIQuarterB30000
import N18.Radial.ChartMidRunIQuarterBaseB30000
import N18.Radial.ChartMidRunIQuarterBaseB60000
import N18.Radial.ChartMidRunIQuarterMiddle
import N18.Radial.ChartMidRunIQuarterDense
import N18.Radial.ChartMidRunIQuarterOuterB30000
import N18.Radial.ChartMidRunIQuarterOuterB60000
import N18.Radial.ChartMidRunIQuarterEnd
import N18.Radial.ChartMidRunIEquatorialB0
import N18.Radial.ChartMidRunIEquatorialB30000
import N18.Radial.ChartMidRunIEquatorialBase
import N18.Radial.ChartMidRunIEquatorialDense
import N18.Radial.ChartMidRunIEquatorialEnd
import N18.Radial.ChartMidRunIEquatorialTip
import N18.Radial.ChartMidRunIRegularB0
import N18.Radial.ChartMidRunIRegularB30000
import N18.Radial.ChartMidRunIRegularB60000
import N18.Radial.ChartMidRunIEndB0
import N18.Radial.ChartMidRunIEndB15000
import N18.Radial.ChartMidRunIEndB30000
import N18.Radial.ChartMidRunIEndB45000
import N18.Radial.ChartMidRunIEndB60000
import N18.Radial.ChartMidRunIEndPoleB0
import N18.Radial.ChartMidRunIEndPoleB15000
import N18.Radial.ChartMidRunIEndPoleB30000
import N18.Radial.ChartMidRunIEndPoleB45000
import N18.Radial.ChartMidRunIEndPoleB60000

namespace N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

theorem wholeInner : InnerRows :=
  ⟨⟨iFirstB0,iFirstB15000,iFirstB30000,iFirstB45000,iFirstB60000⟩,⟨iRim0,iRim1,iRim2,iRim3,iRim4⟩,⟨⟨iSecondB0,iSecondB15000,iSecondB30000,iSecondB45000⟩,iSecondBase,iSecondDense,iSecondOuter,iSecondEnd⟩,⟨⟨iSecondHighB0,iSecondHighB15000,iSecondHighB30000,iSecondHighB45000⟩,iSecondPeak⟩,⟨⟨iPolarB0,iPolarB30000⟩,iPolarBand,iPolarTip⟩,⟨iQuarterB0,iQuarterB30000,iQuarterBaseB30000,iQuarterBaseB60000,iQuarterMiddle,iQuarterDense,iQuarterOuterB30000,iQuarterOuterB60000,iQuarterEnd⟩,⟨⟨iEquatorialB0,iEquatorialB30000⟩,iEquatorialBase,iEquatorialDense,iEquatorialEnd,iEquatorialTip⟩,⟨⟨iRegularB0,iRegularB30000⟩,iRegularB60000⟩,⟨iEndB0,iEndB15000,iEndB30000,iEndB45000,iEndB60000⟩,⟨iEndPoleB0,iEndPoleB15000,iEndPoleB30000,iEndPoleB45000,iEndPoleB60000⟩⟩

theorem innerNodes : Curvature.InnerNodes := wholeInner.valid

end N18.Interpolation.LabelLaw.Ball.Chart.Mid.Generated

import N18.Radial.ChartMidTensor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule

/-- Paired, positive quadratures. Each weight is for the average of the
two evaluations at opposite abscissae. -/
def scale : ℚ := 1208925819614629174706176

def rule7 : Rule 7 :=
  ⟨![1192343961801431982788769/scale,
     1122408902691798501227174/scale,
     1000025027807014748126695/scale,
     830886138264786168634912/scale,
     622897380014601457090635/scale,
     385783182155315052529090/scale,
     130630417429442151924807/scale],
   ![42456822365986577640365/scale,
     96905181218353994439916/scale,
     146906937667271609756739/scale,
     190046967702734674231698/scale,
     224302159241000818026946/scale,
     248069720937930038173600/scale,
     260238030481351462436912/scale]⟩

def rule5 : Rule 5 :=
  ⟨![1177380748215660043122358/scale,
     1045797439593071101051711/scale,
     821355769209919459458932/scale,
     523942882064905405405569/scale,
     179978032272954649678107/scale],
   ![80600709563189948884890/scale,
     180675594764377757281409/scale,
     264859160371021363309172/scale,
     325523489336779639931019/scale,
     357266865579260465299686/scale]⟩

def rule4 : Rule 4 :=
  ⟨![1160919201833898622348015/scale,
     963110674166768167449833/scale,
     635329699392149292041371/scale,
     221758875524769927303270/scale],
   ![122377791203232352630998/scale,
     268842174343294820792910/scale,
     379248063986481119690503/scale,
     438457790081620881591765/scale]⟩

def rule3 : Rule 3 :=
  ⟨![1127286471723700665557850/scale,
     799353099470614922560481/scale,
     288472895111404538315772/scale],
   ![207118602369548799276317/scale,
     436133980382683880490160/scale,
     565673236862396494939699/scale]⟩

def rule2 : Rule 2 :=
  ⟨![1041049921293758705536242/scale,
     411011861769259324158148/scale],
   ![420530703764716308483818/scale,
     788395115849912866222358/scale]⟩

def fineBound : ℚ := 1/10000000000000000

theorem rules_ok :
    (rule7.Valid ∧ rule7.tolerance (161/32) ≤ fineBound) ∧
    (rule5.Valid ∧ rule5.tolerance (161/64) ≤ fineBound) ∧
    (rule4.Valid ∧ rule4.tolerance (161/128) ≤ fineBound) ∧
    (rule3.Valid ∧ rule3.tolerance (161/512) ≤ fineBound) ∧
    (rule2.Valid ∧ rule2.tolerance (161/4096) ≤ fineBound) := by
  unfold Valid
  native_decide

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball

import N18.Radial.ChartFirstInlandTwinPair

namespace N18.Radial.TinyNative.Twin
open Delta
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_eq)

theorem signed_eq (a b : List Patch) (l u : ℚ) :
    signed (store a b l u) = Directed.rawClip (matrixCache a).read (matrixCache b).read l u := by
  rw [signed,Directed.rawClip]
  apply congrArg tabulate
  apply funext
  rintro ⟨i,p,x⟩
  apply congrArg tabulate
  apply funext
  rintro ⟨j,q,y⟩
  simp only [read,cell,chord_eq,Cap.peak,Index.read,matrixCache,get_eq]
  cases p <;> cases q <;> rfl

theorem full_eq (a b : List Patch) (l u : ℚ) :
    full (store a b l u) = Cap.clip (matrixCache a).read (matrixCache b).read l u := by
  simp only [full,Thin.half_eq,Cap.clip]
  apply congrArg tabulate
  apply funext
  rintro ⟨i,p,x⟩
  apply congrArg tabulate
  apply funext
  rintro ⟨j,q,y⟩
  simp only [read,cell,chord_eq,Cap.peak,Cap.swap,Index.read,matrixCache,get_eq]
  cases p <;> cases q
  · rfl
  · exact max_comm _ _
  · exact max_comm _ _
  · rfl

theorem wind_eq (D : Key → Node) (bot top : List Entry) (l u : ℚ)
    (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) :
    wind D bot top l u t c g r gs = Directed.wind D bot top l u t c g r gs := by
  simp only [wind,combined,plot,signed_eq,full_eq,orbit,Directed.wind]

end N18.Radial.TinyNative.Twin

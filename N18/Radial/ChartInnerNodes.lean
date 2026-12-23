import N18.Radial.ChartInnerBends

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Real Chord N18.Interpolation.LabelLaw.Ball.Offers


def TwoNodes (g : ℝ → ℝ → ℝ) (knots : List ℕ) :=
  Nodes (g 0) (1/500) knots ∧ Nodes (g (3/100)) (1/500) knots

def FourNodes (g : ℝ → ℝ → ℝ) (knots : List ℕ) :=
  Nodes (g 0) (1/860) knots ∧ Nodes (g (3/200)) (1/950) knots ∧
  Nodes (g (3/100)) (1/1080) knots ∧ Nodes (g (9/200)) (1/1250) knots

def Equatorial (g : ℝ → ℝ → ℝ) :=
  TwoNodes g (0::lowerGrid) ∧
  Nodes (g (3/50)) (1/1250) (0::baseGrid) ∧
  Nodes (g (3/50)) (1/2300) (458600::denseGrid) ∧
  Nodes (g (3/50)) (1/1250) (815063::endGrid) ∧
  Nodes (g (3/50)) (1/2020) [984167,990000]

def Regular (g : ℝ → ℝ → ℝ) :=
  TwoNodes g (0::lowerGrid) ∧ Nodes (g (3/50)) (1/1250) (0::lowerGrid)

def Quarter (g : ℝ → ℝ → ℝ) :=
  Nodes (g 0) (1/500) (0::lowerGrid) ∧
  Nodes (g (3/100)) (1/645) (0::lowerGrid) ∧
  Nodes (g (3/100)) (1/500) (0::baseGrid) ∧
  Nodes (g (3/50)) (1/1250) (0::baseGrid) ∧
  Nodes (g (9/200)) (1/1050) (458600::middleGrid) ∧
  Nodes (g (3/50)) (1/4600) (458600::denseGrid) ∧
  Nodes (g (3/100)) (1/500) (815063::outerGrid) ∧
  Nodes (g (3/50)) (1/1250) (815063::outerGrid) ∧
  Nodes (g (3/50)) (1/2020) [977012,984167,990000]

def Polar (g : ℝ → ℝ → ℝ) :=
  TwoNodes g (990000::upperGrid) ∧
  Nodes (g (3/50)) (1/2020) (990000::polarBase) ∧
  g (3/50) (angle 1000000) ≤ -1/2220

def Fifth (g : ℝ → ℝ → ℝ) :=
  FourNodes g (0::lowerGrid) ∧
  Nodes (g (3/50)) (1/1620) (0::baseGrid) ∧
  Nodes (g (3/50)) (1/4600) (458600::denseGrid) ∧
  Nodes (g (3/50)) (1/1620) (815063::outerGrid) ∧
  Nodes (g (3/50)) (1/2100) [977012,984167,990000]

def FifthPole (g : ℝ → ℝ → ℝ) :=
  FourNodes g (990000::upperGrid) ∧ Nodes (g (3/50)) (1/2100) (990000::upperGrid)

variable {g : ℝ → ℝ → ℝ}

def Tip (g : ℝ → ℝ → ℝ) (a b : ℕ) (c : ℝ) :=
  ∀ y ∈ Icc (angle a) (angle b), Support (fun z => g z y) (23/10) c (3/50)

theorem within {i j k l : ℕ} {y : ℝ} (hl : i ≤ j) (hr : k ≤ l)
    (h : y ∈ Icc (angle j) (angle k)) : y ∈ Icc (angle i) (angle l) :=
  ⟨(monotone_angle hl).trans h.1,h.2.trans (monotone_angle hr)⟩

theorem Equatorial.valid (n : Equatorial g) (h : Bends g 0 990000)
    (p : Tip g 977012 990000 (3/100)) : EquatorialGrid g := by
  obtain ⟨⟨a,b⟩,c,d,e,f⟩ := n
  exact ⟨h.init a b,h.at₄,c,d,e,f,
    fun y hy => h.last y (within le_rfl (by decide) hy),
    fun y hy => p y (within (by decide) le_rfl hy)⟩

theorem Regular.valid (n : Regular g) (h : Bends g 0 990000) : RegularGrid g :=
  ⟨h.init n.1.1 n.1.2,h.at₄,n.2,h.last⟩

theorem Quarter.valid (n : Quarter g) (h : Bends g 0 990000)
    (p : Tip g 977012 990000 (3/100)) : QuarterGrid g := by
  obtain ⟨a,b,c,d,e,f,u,v,w⟩ := n
  refine ⟨a,b,h.zero,h.at₂,h.first,h.at₄,c,d,e,h.at₃.shrink (by decide) (by decide),
    f,u,v,w,fun y hy => h.last y (within le_rfl (by decide) hy),?_,p⟩
  intro y hy
  have t : y ∈ Icc (angle 0) (angle 990000) := within (by decide) (by decide) hy
  exact ⟨relax (h.upper y t) (by norm_num),relax (h.edge y t) (by norm_num)⟩

theorem Polar.valid (n : Polar g) (h : Bends g 990000 1000000)
    (p : Tip g 990000 1000000 (3/100)) : PolarGrid g :=
  ⟨h.init n.1.1 n.1.2,h.at₄,n.2.1,n.2.2,p⟩

theorem Fifth.valid (n : Fifth g) (h : Bends g 0 990000)
    (p : Tip g 977012 990000 (9/200)) : FifthGrid g := by
  obtain ⟨⟨a,b,c,d⟩,u,v,w,x⟩ := n
  exact ⟨h.four a b c d,h.at₄,u,v,w,x,fun y hy => h.edge y (within le_rfl (by decide) hy),p⟩

theorem FifthPole.valid (n : FifthPole g) (h : Bends g 990000 1000000)
    (p : Tip g 990000 1000000 (9/200)) : FifthPolar g := by
  obtain ⟨⟨a,b,c,d⟩,f⟩ := n
  exact ⟨h.four a b c d,h.at₄,f,p⟩

def Readings (g h : ℝ → ℝ → ℝ) :=
  ((Equatorial g ∨ Regular g ∨ Quarter g) ∧ Polar h) ∨
  (Fifth g ∧ FifthPole h) ∨
  (FineNodes g (0::fineLow) ∧ (FineNodes h (990000::fineHigh) ∨ PoleNodes h))

def InnerNodes := Middle.Data Readings high (3/50) highPairs

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball

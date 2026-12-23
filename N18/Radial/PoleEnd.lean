import N18.Radial.PoleChain

namespace N18.Interpolation.Chord
open Real Set
noncomputable section

def pole0 : List PolePoint :=
  [(992341,23000),(994371,23000),(996090,23000),(997497,23000),
   (998592,8840),(999022,8840),(999374,8840),(999648,8840),
   (999843,8840),(999961,8840),(1000000,8840)]

theorem checkPole0 : poleCheck 560 1000000 (990000,23000) pole0 = true := by
  decide +kernel

def pole1 : List PolePoint :=
  [(992341,14400),(994371,14400),(996090,14400),(997497,14400),
   (998592,14400),(999374,14400),(999843,14400),(999961,7800),
   (1000000,7800)]

theorem checkPole1 : poleCheck 450 1000000 (990000,14400) pole1 = true := by
  decide +kernel

def pole2 : List PolePoint :=
  [(992341,12500),(994371,12500),(996090,12500),(997497,12500),
   (998592,12500),(999374,12500),(999843,12500),(1000000,12500)]

theorem checkPole2 : poleCheck 360 1000000 (990000,12500) pole2 = true := by
  decide +kernel

def pole3 : List PolePoint :=
  [(992341,11200),(994371,11200),(996090,11200),(997497,11200),
   (998592,11200),(999374,11200),(999843,11200),(1000000,11200)]

theorem checkPole3 : poleCheck 290 1000000 (990000,11200) pole3 = true := by
  decide +kernel

def pole4 : List PolePoint :=
  [(992341,10700),(994371,10700),(996090,10700),(997497,10700),
   (998592,10700),(999374,10700),(999843,10700),(1000000,10700)]

theorem checkPole4 : poleCheck 271 1000000 (990000,10700) pole4 = true := by
  decide +kernel

structure PoleMargins (g : ℝ → ℝ → ℝ) : Prop where
  m0 : poleMargins (g 0) (-1/200000 - (4000/1000000)^2) ((990000,23000)::pole0)
  b0 : Bounded (g 0) (560/100) 990000 1000000
  c0 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => g c y) (107/100) 0 (3/200)
  m1 : poleMargins (g (3/200)) (-1/200000 - (7500/1000000)^2) ((990000,14400)::pole1)
  b1 : Bounded (g (3/200)) (450/100) 990000 1000000
  c1 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => g c y) (107/100) (3/200) (3/100)
  m2 : poleMargins (g (3/100)) (-1/200000 - (6200/1000000)^2) ((990000,12500)::pole2)
  b2 : Bounded (g (3/100)) (360/100) 990000 1000000
  c2 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => g c y) (107/100) (3/100) (9/200)
  m3 : poleMargins (g (9/200)) (-1/200000 - (6200/1000000)^2) ((990000,11200)::pole3)
  b3 : Bounded (g (9/200)) (290/100) 990000 1000000
  c3 : ∀ y ∈ Icc (angle 990000) (angle 1000000),
    Support (fun c => g c y) (107/100) (9/200) (3/50)
  m4 : poleMargins (g (3/50)) (-1/200000 - (7000/1000000)^2) ((990000,10700)::pole4)
  b4 : Bounded (g (3/50)) (271/100) 990000 1000000

theorem PoleMargins.bound {g : ℝ → ℝ → ℝ} (h : PoleMargins g)
    {c y : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (hy : y ∈ Icc (angle 990000) (angle 1000000)) :
    g c y ≤ -1/200000 := by
  have a0 := (poleSeries checkPole0 h.m0 h.b0).2 _ hy
  have a1 := (poleSeries checkPole1 h.m1 h.b1).2 _ hy
  have a2 := (poleSeries checkPole2 h.m2 h.b2).2 _ hy
  have a3 := (poleSeries checkPole3 h.m3 h.b3).2 _ hy
  have a4 := (poleSeries checkPole4 h.m4 h.b4).2 _ hy
  rcases le_total c (3/100) with t|t
  · rcases le_total c (3/200) with u|u
    · exact unequal (g := fun v => g v y) (h.c0 _ hy) a0 a1 (by norm_num) ⟨hc.1,u⟩
    · exact unequal (g := fun v => g v y) (h.c1 _ hy) a1 a2 (by norm_num) ⟨u,t⟩
  · rcases le_total c (9/200) with u|u
    · exact unequal (g := fun v => g v y) (h.c2 _ hy) a2 a3 (by norm_num) ⟨t,u⟩
    · exact unequal (g := fun v => g v y) (h.c3 _ hy) a3 a4 (by norm_num) ⟨u,hc.2⟩

theorem extended_grid {g h : ℝ → ℝ → ℝ}
    (gl : FineGrid g 0 990000 fineLow) (gh : PoleMargins h)
    {c t : ℝ} (hc : c ∈ Icc (0:ℝ) (3/50)) (ht : t ∈ Icc (0:ℝ) 1) :
    (if t < 99/100 then g else h) c (arcsin t) ≤ -1/200000 := by
  split
  · rename_i hlt
    apply gl.bound fine_low_spacing hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.1]
  · rename_i hge
    apply gh.bound hc
    constructor <;> apply arcsin_le_arcsin <;> norm_num <;> linarith [ht.2]

#print axioms extended_grid
end
end N18.Interpolation.Chord

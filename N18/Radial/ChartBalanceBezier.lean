import N18.Radial.ChartBalanceBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


def bez (t a b c : ℝ) :=
  blend t (blend t a b) (blend t b c)

theorem bez_value (t a b c : ℝ) :
    bez t a (a+b/2) (a+b+c) = a+t*(b+t*c) := by
  unfold bez blend
  ring

theorem bez_nonneg {t a b c : ℝ} (h : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ bez t a b c :=
  blend_nonneg h.1 h.2 (blend_nonneg h.1 h.2 ha hb) (blend_nonneg h.1 h.2 hb hc)

theorem bez_scale (k t a b c : ℝ) : k * bez t a b c = bez t (k*a) (k*b) (k*c) := by
  unfold bez blend
  ring

namespace Sample

def join (t : ℝ) (a b c : Sample ℝ) : Sample ℝ :=
  ⟨bez t a.x b.x c.x,bez t a.xx b.xx c.xx,
    bez t a.p b.p c.p,bez t a.z b.z c.z,bez t a.u b.u c.u,
    bez t a.q b.q c.q,bez t a.y b.y c.y,bez t a.v b.v c.v⟩

def cross (t : ℝ) (a b : Sample ℝ) : Sample ℝ :=
  ⟨blend t a.x b.x,blend t a.xx b.xx,
    blend t a.p b.p,blend t a.z b.z,blend t a.u b.u,
    blend t a.q b.q,blend t a.y b.y,blend t a.v b.v⟩

theorem join_eq (t : ℝ) (a b c : Sample ℝ) :
    join t a b c = cross t (cross t a b) (cross t b c) := rfl

theorem total_cross (C : Context) (m n t : ℝ) (a b : Sample ℝ) (w z r : ℝ) :
    total C m n (cross t a b) w z r =
    blend t (total C m n a w z r) (total C m n b w z r) := by
  simp only [total,cross,combine,blend]
  ring

theorem total_join (C : Context) (m n t : ℝ) (a b c : Sample ℝ) (w z r : ℝ) :
    total C m n (join t a b c) w z r =
    bez t (total C m n a w z r) (total C m n b w z r) (total C m n c w z r) := by
  rw [join_eq,total_cross,total_cross,total_cross]
  rfl

end Sample
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball

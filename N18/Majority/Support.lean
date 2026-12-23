import N18.Majority.Perturb

/-! # Sign and amount guarantees for a positive move -/
noncomputable section
namespace N18.Majority
open Real
open Harmonic (M H U prob Dir Ray sg tiltX tiltY m_pos h_pos u_pos demand quoteAt)
open Fence (dil)

def marginTicks (g : Spec) := g.eps*1000000
def branch (j : Bool) (a p : ℝ) := max (oriented j p-a) 0

/-- A single vertex used in the interpolation for a physical setting. -/
structure Setting (g : Spec) (b : Budget) (c s t u : ℝ) (v : Model) (d : Dir) : Prop where
  budget : b.check g = true
  model : Accurate v
  tilt : inclination d = true
  c0 : 0 ≤ c
  c1 : c ≤ 14/100
  cs : c^2+s^2=1
  s0 : 98/100 ≤ s
  s1 : s ≤ 1
  tv : t^2+u^2=1
  dc : |v.arc.C-c| ≤ prob b.bias
  dt : (d.T-t)^2+(d.B-u)^2 ≤ (prob b.tilt+2/M)^2

structure Nearby (b : Budget) (z y : ℝ) (p : Band) : Prop where
  band : Enclosure p
  y0 : 0 ≤ y
  y1 : y ≤ 1
  length : ∀ w, p.y ≤ w ∧ w ≤ p.Y → (p.Z-z)^2+(w-y)^2 ≤ (prob b.spread)^2

structure BeamPoint (b : Budget) (θ : ℝ) (d : Dir) (r : Ray) where
  φ : ℝ
  x : ℝ
  valid : r.Valid
  angle : |θ-φ| ≤ prob b.turn
  coord : |dil*x-cos φ| ≤ 1/100000
  near : |sg d.flip*x-r.X| ≤ 1/U

variable {g : Spec} {b : Budget} {c s t u z y θ x w : ℝ} {p : Band}
  {v : Model} {d : Dir} {r : Ray}

theorem vertical (d : Dir) : d.T = sg d.negT*tiltX d.pt := by
  unfold Dir.T Dir.x sg tiltX
  split <;> simp [neg_div]

theorem transverse_coord (d : Dir) : d.B = sg d.negH*tiltY d.pt := by
  unfold Dir.B Dir.y sg tiltY
  split <;> simp [neg_div]

theorem horizontal_limit (h : inclination d = true) : |d.B| ≤ 101/100 := by
  have e : tiltY d.pt ≤ 101/100 := by
    apply (div_le_iff₀ u_pos).mpr
    exact (Nat.cast_le (α:=ℝ) |>.mpr (inclined h).1.2).trans (by norm_num [limit,U])
  have f : 0 ≤ tiltY d.pt := by unfold tiltY;positivity
  rw [transverse_coord,abs_mul,abs_of_nonneg f]
  have he : |sg d.negH| = 1 := by cases d.negH <;> norm_num [sg]
  rwa [he,one_mul]

theorem orient_dir (d : Dir) (j : Bool) (s z y x : ℝ) :
    oriented j (projection s (tiltX d.pt) (tiltY d.pt) z y (sg d.flip*x)) =
      oriented (j != d.negT) (projection s d.T d.B z y x) := by
  rw [vertical,transverse_coord,Dir.flip]
  cases d.negT <;> cases d.negH <;> cases j <;>
    simp [projection,oriented,sg] <;> ring

theorem margin_cost (g : Spec) : (marginTicks g:ℝ)/H = prob g.eps := by
  norm_num [marginTicks,H,M,prob]
  ring

theorem safe_branch (a : Setting g b c s t u v d) (h : Nearby b z y p)
    (w : BeamPoint b θ d r)
    (k : marginTicks g < (reply (light v d.pt p) r).cost.toNat) :
    let o := reply (light v d.pt p) r
    (o.cost.toNat:ℝ)/H-prob g.eps ≤
      oriented (o.plus != d.negT) (spin s t u z y θ)-c*z := by
  have he := a.budget
  simp only [Budget.check,decide_eq_true_eq] at he
  have hn : 128 < marginTicks g := by unfold marginTicks;omega
  obtain ⟨s',y',e,f⟩ := vertex_branch a.model.sane (inclined a.tilt).1 h.band.ok
    w.valid w.near (hn.trans k)
  dsimp only at f ⊢
  have hv : s'=v.arc.lower ∨ s'=v.arc.upper := e.imp And.left And.left
  have hy : p.y ≤ y' ∧ y' ≤ p.Y := by
    rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨le_rfl,h.band.ok.sorted⟩
    · exact ⟨h.band.ok.sorted,le_rfl⟩
  have hr := a.model.range hv
  rw [orient_dir] at f
  have ht := move_all a.budget (by linarith only [a.s0] : 0 ≤ s) a.s1
    (by linarith only [hr.1] : 0 ≤ s') hr.2 a.c0 a.c1 a.dc
    (transverse_span a.model ⟨a.c0,a.c1⟩ a.s0 a.cs a.dc hv)
    (horizontal_limit a.tilt) a.dt a.tv h.y0 h.y1 (p.yn.trans hy.1)
    (hy.2.trans h.band.ok.radius) p.nonneg h.band.ok.unit (h.band.bound hy)
    (h.length y' hy) w.angle w.coord ((reply (light v d.pt p) r).plus != d.negT)
  linarith only [f,ht]

#print axioms safe_branch
end N18.Majority

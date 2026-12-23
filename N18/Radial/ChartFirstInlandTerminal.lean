import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Terminal
open Mesh Mosaic Latitude.Dawn

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem restrict {a b i j l u : ℕ} (d : Done a b i j) (hl : i ≤ l) (hu : u ≤ j) :
    Done a b l u := by
  intro p t E hp hq ht hi hc he
  have h₁ : (i:ℝ) ≤ l := by exact_mod_cast hl
  have h₂ : (u:ℝ) ≤ j := by exact_mod_cast hu
  refine d hp hq ht hi ?_ he
  unfold rad at hc
  constructor <;> unfold rad <;> linarith only [h₁,h₂,hc.1,hc.2]

theorem source : row152.source = 304 ∧ row152.mode = true ∧
    ∃ b ∈ sheets true, row152 ∈ b.rows := by
  exact ⟨rfl,rfl,(sheets true)[17],List.getElem_mem _,List.getElem_mem
    (l:=(sheets true)[17].rows) (n:=4) (by decide)⟩

theorem low {u : Run} {k : ℕ} (hk : k < u.n) :
    999815000000 ≤ edge row152 u k := by
  have d : (u.n-k)^2 ≤ u.n^2 := Nat.pow_le_pow_left (Nat.sub_le ..) 2
  have h : 185000000*(u.n-k)^2/u.n^2 ≤ 185000000 :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm (u.n^2)]; exact Nat.mul_le_mul_left 185000000 d)
  unfold edge
  split
  · exact Nat.le_refl _
  · rw [if_neg hk.ne,if_pos (show row152.kind = 1 by rfl)]
    change 999815000000 ≤ 1000000000000 - 185000000*(u.n-k)^2/u.n^2
    omega

def interval (i j first last : ℕ) :=
  row152.runs.all fun u =>
    decide (first < u.start+u.n → u.start < last →
      i*10000 ≤ u.l ∧ u.r ≤ j*10000)

def Covers (first last : ℕ) : Prop :=
  ∀ u ∈ row152.runs, ∀ k < u.n, first ≤ u.start+k → u.start+k < last →
    ∀ {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p) (hq : p ≤ 53/100)
      (ht : t ∈ Icc (0:ℝ) 1), InCell row152 u k t (2*p-1) →
      Shape E → Offers.paid hp hq ht E

theorem row {i j first last : ℕ} (d : Done 999815 1000000 i j)
    (h : interval i j first last = true) : Covers first last := by
  intro u hw k hk hm hn p t E hp hq ht ha he
  obtain ⟨l,r⟩ := of_decide_eq_true (List.all_eq_true.mp h _ hw) (by omega) (by omega)
  have l' : (i:ℝ)*10000 ≤ u.l := by exact_mod_cast l
  have r' : (u.r:ℝ) ≤ j*10000 := by exact_mod_cast r
  have a' : (999815000000:ℝ) ≤ edge row152 u k := by exact_mod_cast low hk
  have tl := ha.1.1
  have hc := ha.2
  unfold tiltUnit at tl
  unfold biasUnit at hc
  refine d hp hq ht ⟨⟨?_,by simpa [rad] using ht.2⟩,Or.inr rfl⟩ ?_ he
  · norm_num [rad]; linarith only [tl,a']
  · constructor <;> unfold bias rad <;> linarith only [hc.1,hc.2,l',r']

end Chart.First.Inland.Terminal
end
end N18.Interpolation.LabelLaw.Ball

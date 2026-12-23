import N18.Radial.ChartCaps

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

open Phase N18.Interpolation.LabelLaw.Ball.Offers
variable (L : Layout)

theorem feature (s b : Bool) (q : Node) (hq : q ∈ Lattice.list) (r : Slot) :
    L.grid.FeatureTest L.weight (fun k => L.columns k s b q r) s b q r := by
  intro v
  refine ⟨?_,fun _ => L.sample_pos v s b q r⟩
  intro h
  have ⟨l,u⟩ := L.tile_range v
  have a := known_of_mem v.2.1.1 hq
  by_cases e : rising v.2.1.1 q = true
  · obtain ⟨p,g,j⟩ := of_decide_eq_true e
    have p' : (q.l:ℝ) < q.m := by exact_mod_cast p
    refine .inr (.inl ⟨p',le_trans (by exact_mod_cast g) l,
      u.trans (by exact_mod_cast j),?_⟩)
    intro t w
    apply L.cap_value h
    rw [slope,if_pos e]
    apply le_trans _ (le_max_right _ _)
    have m := L.boost_ok v q t p'
    cases t <;> exact m
  by_cases f : falling v.2.1.1 q = true
  · obtain ⟨p,g,j⟩ := of_decide_eq_true f
    have p' : (q.m:ℝ) < q.r := by exact_mod_cast p
    refine .inr (.inr (.inl ⟨p',le_trans (by exact_mod_cast g) l,
      u.trans (by exact_mod_cast j),?_⟩))
    intro t w
    apply L.cap_value h
    rw [slope,if_neg e,if_pos f]
    apply le_trans _ (le_max_right _ _)
    cases t <;> exact le_rfl
  simp only [known,Bool.or_eq_true,e,f,Bool.false_eq_true,false_or] at a
  refine .inl ⟨?_,L.sample_pos v s b q r⟩
  rcases of_decide_eq_true a with ⟨p,g⟩|⟨p,g⟩
  · exact .inl ⟨u.trans (by exact_mod_cast p),by exact_mod_cast g⟩
  · exact .inr ⟨le_trans (by exact_mod_cast p) l,by exact_mod_cast g⟩

theorem assemble {ps : List Patch} (h : ps.all Bank.matchPair = true)
    {δ : ℝ} (hd : ∀ i, L.dy i ≤ δ) :
    L.grid.Data L.weight L.payload (sizeError δ) Lattice.list L.columns ps :=
  ⟨L.weights,L.north hd,Lattice.support Bank.known_zero,Lattice.support h,
    fun s b q hq _ r => L.feature s b q hq r⟩

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball

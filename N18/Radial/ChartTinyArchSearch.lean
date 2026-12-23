import N18.Radial.ChartTinyArchFlows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


theorem paid_jump {x y r : ℤ} (h : 0 ≤ TinyNative.Delta.charge x y)
    (v : TinyNative.Delta.charge x y ≤ r) : x ≤ r*y :=
  (charge_bound h).2.trans (mul_le_mul_of_nonneg_right v (charge_bound h).1)

theorem search_admits {es : List Event} {p d m b r u : ℤ}
    (h : 0 < search es p d m b r) (g : search es p d m b r ≤ u)
    (hb : m*m ≤ u*b) :
    ∃ ts, Ledger.Admits u p m b ts ∧ ∀ x : ℝ,
      Ledger.value ts x = (d:ℝ)*(max 0 (x-p))^2 + flows x es := by
  induction es generalizing p d m b r with
  | nil =>
    rw [search] at h
    have hd : d = 0 := by split at h <;> omega
    exact ⟨[],by rw [Ledger.Admits,pow_two]; exact_mod_cast hb,
      fun x => by simp [hd,flows,Ledger.value]⟩
  | cons e es ih =>
    rw [search] at h g
    split at h
    case isFalse => omega
    rename_i he
    rw [if_pos he] at g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨hp,hd⟩,hs⟩,ht⟩ := he
    have hg := (search_bound h).trans g
    have hst := (le_max_right ..).trans hg
    have hx := paid_jump hs ((le_max_left ..).trans hst)
    have hy := paid_jump ht ((le_max_right ..).trans hst)
    obtain ⟨ts,hv,ha⟩ := ih h g hy
    refine ⟨stage p d e.p :: ts,?_,?_⟩
    · rw [Ledger.Admits]
      refine ⟨⟨by simp only [stage]; exact_mod_cast hd,le_rfl,zero_le_one,by simp only [stage]; exact sub_nonneg.mpr (by exact_mod_cast hp)⟩,
        by rw [pow_two]; exact_mod_cast hb,?_,?_⟩
      · simp only [Ledger.Row.mass,stage]
        exact_mod_cast hx
      · simp only [Ledger.Row.price,Ledger.Row.mass,Ledger.Row.fee,stage,one_mul,add_sub_cancel]
        push_cast at hv
        convert hv using 1
        ring
    intro x
    rw [show Ledger.value (stage p d e.p::ts) x =
      (stage p d e.p).excess x + Ledger.value ts x by simp [Ledger.value],stage_excess,ha]
    simp only [flows,List.map_cons,List.sum_cons,surge,Int.cast_add]
    ring

theorem scheduled {es : List Event} (h : 0 < schedule es) (x : ℝ) :
    flows x es ≤ (schedule es:ℝ)*x^2 := by
  obtain ⟨ts,g,v⟩ := search_admits (es := es.mergeSort (fun a b => a.p ≤ b.p)) h
    (le_refl (schedule es)) (by simp)
  have w := g.support (by exact_mod_cast h) x
  rw [v,flows,((List.mergeSort_perm _ _).map (surge x)).sum_eq] at w
  simpa only [flows,Int.cast_zero,mul_zero,sub_zero,zero_mul,zero_add] using w

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
